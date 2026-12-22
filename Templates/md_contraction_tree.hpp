// Arbol de conjuntos extremos por minimum degree ordering (flat pairs).
//
// Es la version del "extreme set tree" que usa main.cpp (y la solucion de
// referencia de Library Checker "Global Minimum Cut of Dynamic Star Augmented
// Graph", problema de Plumn): en cada fase se corre un MINIMUM DEGREE ordering
// (se saca repetidamente el vertice de menor grado actual) y se contraen los
// dos ultimos vertices x, y, que forman un "flat pair". Tras k-1 fases queda
// un arbol binario con las k hojas del componente.
//
// Fase 2 (limpieza): postorder. Un nodo y sigue vivo si delta(V(y)) es
// estrictamente menor que la de todos sus hijos vivos; si no, se borra y sus
// hijos se reenganchan al padre. Con esta limpieza el arbol contiene
// EXACTAMENTE los conjuntos extremos del grafo (Nagamochi, "Minimum Degree
// Orderings", Algorithmica 2008). Sin limpieza solo sirve para el corte minimo
// global (que es lo que usa main.cpp).
//
// Para cada nodo u, leaves(u) es el conjunto de hojas de su subarbol y
// val[u] = delta(leaves(u)) con los pesos originales.
//
// Uso:
//   MdContractionTree tree;
//   tree.build(n, edges);        // edges: {u, v, w} 0-based, w >= 0
//   // tree.build(n, edges, false) deja el arbol SIN limpiar (identico a main.cpp)
//   // Nodos 0..n-1 = hojas (vertices originales); cada hoja es el extremo {v}.
//   // Nodos >= n vivos = conjuntos extremos no triviales (el root es V).
//   tree.root, tree.par[u], tree.ch[u], tree.val[u], tree.alive[u]
//   tree.leaves(u)              // vertices originales del subarbol de u
//   tree.tree()                 // adyacencia {vecino, delta(subarbol)}
//   tree.extreme_sets()         // todos los extremos (incluye singletons)
//   tree.min_cut()              // corte minimo global
//
// Complejidad: O(n^3) en el peor caso denso (igual que main.cpp, con escaneo
// hibrido O(k^2) por fase); con heap, O(n*m + n^2 log n). No usa max-flow.
// Para pocos miles de vertices y aristas es mucho mas rapido que
// extreme_sets_tree.hpp (Cen-Li-Panigrahi), que necesita max-flows.
#pragma once
#include <bits/stdc++.h>
using namespace std;

#ifndef pb
#define pb push_back
#endif
#ifndef sz
#define sz(x) int((x).size())
#endif
#ifndef all
#define all(v) (v).begin(), (v).end()
#endif
#ifndef FER
#define FER(i, a, b) for (int i = (int)(a); i < (int)(b); ++i)
#endif

using ll = long long;

struct MdContractionTree {
    struct Edge {
        int u, v;
        ll w;
    };

    int n = 0, root = -1, tot = 0;
    vector<int> par;
    vector<vector<int>> ch;
    vector<ll> val;  // val[u] = delta(leaves(u))
    vector<char> alive;

    // Buffers reutilizables (se reutilizan entre builds, no entre fases).
    vector<ll> buf_cost, buf_conn, buf_wt;
    vector<int> buf_head, buf_to, buf_nxt, buf_pos, buf_zstamp, buf_zidx, buf_vis, buf_order;
    int vis_epoch = 0, z_epoch = 0;

    static constexpr ll BIG_C = (ll)4e18;

    // Descarta lazos y aristas de peso 0. Deja (u, v) con u <= v.
    static vector<Edge> normalize(vector<Edge> es) {
        vector<Edge> res;
        res.reserve(sz(es));
        for (auto e : es) {
            if (e.u == e.v or e.w == 0) continue;
            if (e.u > e.v) swap(e.u, e.v);
            res.pb(e);
        }
        sort(all(res), [](const Edge &a, const Edge &b) {
            if (a.u != b.u) return a.u < b.u;
            return a.v < b.v;
        });
        int m = 0;
        FER(i, 0, sz(res)) {
            if (m > 0 and res[m - 1].u == res[i].u and res[m - 1].v == res[i].v) {
                res[m - 1].w += res[i].w;
            } else {
                res[m++] = res[i];
            }
        }
        res.resize(m);
        return res;
    }

    // clean = true deja exactamente los conjuntos extremos.
    // clean = false reproduce el arbol crudo de main.cpp (solo corte minimo).
    void build(int n_, vector<Edge> es, bool clean = true) {
        n = n_;
        root = (n <= 0 ? -1 : max(0, 2 * n - 2));
        tot = (n <= 0 ? 0 : max(1, 2 * n - 1));
        par.assign(tot, -1);
        ch.assign(tot, {});
        val.assign(tot, 0);
        alive.assign(tot, 0);
        if (n <= 0) return;

        es = normalize(es);
        int m_edges = sz(es);

        buf_cost.assign(tot, 0);
        buf_conn.assign(tot, 0);
        buf_head.assign(tot, -1);
        buf_vis.assign(tot, 0);
        buf_pos.assign(tot, -1);
        buf_zstamp.assign(tot, 0);
        buf_zidx.assign(tot, 0);
        buf_to.assign(2 * m_edges, 0);
        buf_wt.assign(2 * m_edges, 0);
        buf_nxt.assign(2 * m_edges, 0);
        buf_order.assign(max(1, n), 0);
        vis_epoch = 0;
        z_epoch = 0;

        auto &cost = buf_cost;
        auto &conn = buf_conn;
        auto &head = buf_head;
        auto &to = buf_to;
        auto &nxt = buf_nxt;
        auto &wt = buf_wt;
        auto &pos = buf_pos;
        auto &vis = buf_vis;
        auto &order = buf_order;
        auto &z_stamp = buf_zstamp;
        auto &z_edge_idx = buf_zidx;

        FER(i, 0, m_edges) {
            cost[es[i].u] += es[i].w;
            cost[es[i].v] += es[i].w;
        }

        vector<int> active(2 * n - 1);
        int active_sz = n;
        FER(i, 0, n) {
            active[i] = i;
            pos[i] = i;
        }
        auto remove_active = [&](int node) {
            int idx = pos[node];
            int last = active[--active_sz];
            active[idx] = last;
            pos[last] = idx;
        };

        using Heap = priority_queue<pair<ll, int>, vector<pair<ll, int>>, greater<pair<ll, int>>>;
        Heap pq;

        FER(t, 0, n - 1) {
            int k = active_sz;
            ++vis_epoch;
            FER(i, 0, k) {
                int v = active[i];
                head[v] = -1;
                conn[v] = cost[v];
            }
            int ptr = 0;
            FER(i, 0, m_edges) {
                int u = es[i].u, v = es[i].v;
                ll w = es[i].w;
                to[ptr] = v;
                wt[ptr] = w;
                nxt[ptr] = head[u];
                head[u] = ptr++;
                to[ptr] = u;
                wt[ptr] = w;
                nxt[ptr] = head[v];
                head[v] = ptr++;
            }

            // Igual que main.cpp: escaneo O(k^2) cuando el grafo contraido es
            // denso, heap con borrado perezoso en caso contrario.
            if (1LL * m_edges * 6 >= 1LL * k * k) {
                FER(step, 0, k) {
                    int best_v = -1;
                    ll best_c = BIG_C;
                    FER(i, 0, k) {
                        int v = active[i];
                        if (vis[v] != vis_epoch and conn[v] < best_c) {
                            best_c = conn[v];
                            best_v = v;
                        }
                    }
                    vis[best_v] = vis_epoch;
                    order[step] = best_v;
                    for (int e = head[best_v]; e != -1; e = nxt[e]) {
                        int u = to[e];
                        if (vis[u] != vis_epoch) conn[u] -= wt[e];
                    }
                }
            } else {
                while (!pq.empty()) pq.pop();
                FER(i, 0, k) pq.push({conn[active[i]], active[i]});
                int popped = 0;
                while (popped < k) {
                    int v = -1;
                    while (!pq.empty()) {
                        auto [c, cand] = pq.top();
                        pq.pop();
                        if (vis[cand] != vis_epoch and c == conn[cand]) {
                            v = cand;
                            break;
                        }
                    }
                    vis[v] = vis_epoch;
                    order[popped++] = v;
                    for (int e = head[v]; e != -1; e = nxt[e]) {
                        int u = to[e];
                        if (vis[u] != vis_epoch) {
                            conn[u] -= wt[e];
                            pq.push({conn[u], u});
                        }
                    }
                }
            }

            int x = order[k - 1];
            int y = order[k - 2];
            int z = n + t;
            ch[z].pb(x);
            ch[z].pb(y);
            val[x] = cost[x];
            val[y] = cost[y];
            remove_active(x);
            remove_active(y);
            active[active_sz] = z;
            pos[z] = active_sz++;

            // Contraccion de x e y en z, fusionando las multi-aristas de z.
            ++z_epoch;
            ll w_xy = 0;
            int write_idx = 0;
            FER(i, 0, m_edges) {
                int u = es[i].u, v = es[i].v;
                ll w = es[i].w;
                if (u == x or u == y) u = z;
                if (v == x or v == y) v = z;
                if (u == v) {
                    w_xy += w;
                    continue;
                }
                if (u == z or v == z) {
                    int other = (u == z) ? v : u;
                    if (z_stamp[other] == z_epoch) {
                        es[z_edge_idx[other]].w += w;
                    } else {
                        z_stamp[other] = z_epoch;
                        z_edge_idx[other] = write_idx;
                        es[write_idx++] = {z, other, w};
                    }
                } else {
                    es[write_idx++] = {u, v, w};
                }
            }
            m_edges = write_idx;
            cost[z] = cost[x] + cost[y] - 2 * w_xy;
        }

        // La raiz es el ultimo nodo interno (2n-2) para n >= 2.
        root = n - 1;
        if (n >= 2) root = 2 * n - 2;
        val[root] = cost[root];

        if (clean)
            cleanup();
        else
            finish_raw();
    }

    // Arbol crudo: todos los nodos vivos salvo los que no existen.
    void finish_raw() {
        alive.assign(tot, 0);
        FER(u, 0, tot) alive[u] = 1;
        FER(u, 0, tot) {
            par[u] = -1;
            for (auto c : ch[u]) par[c] = u;
        }
    }

    // Postorder bottom-up. Los ids crecen de hijos a padres, asi que basta
    // recorrer u = 0 .. tot-1 (un hijo siempre tiene id menor que su padre).
    // Los nodos internos sin hojas reales se descartan.
    void cleanup() {
        alive.assign(tot, 0);
        for (int u = 0; u < tot; ++u) {
            vector<int> nc;
            for (auto c : ch[u]) {
                if (alive[c]) {
                    nc.pb(c);
                } else {
                    // El hijo se borro: sus hijos sobrevivientes se reenganchan.
                    for (auto g : ch[c]) nc.pb(g);
                }
            }
            ch[u] = nc;
            if (u != root) {
                bool ok = true;
                if (u >= n) {
                    if (nc.empty()) ok = false;
                    for (auto c : nc)
                        if (val[c] <= val[u]) {
                            ok = false;
                            break;
                        }
                }
                if (!ok) {
                    alive[u] = 0;
                    continue;
                }
            }
            alive[u] = 1;
        }
        FER(u, 0, tot) {
            par[u] = -1;
            if (!alive[u]) continue;
            for (auto c : ch[u])
                if (alive[c]) par[c] = u;
        }
    }

    bool is_leaf(int u) const { return u >= 0 and u < n; }

    vector<int> leaves(int u) const {
        vector<int> res;
        if (u < 0 or u >= tot or !alive[u]) return res;
        vector<int> st;
        st.pb(u);
        while (!st.empty()) {
            int v = st.back();
            st.pop_back();
            if (v < n) {
                res.pb(v);
                continue;
            }
            for (auto c : ch[v])
                if (alive[c]) st.pb(c);
        }
        sort(all(res));
        return res;
    }

    // Adyacencia del arbol: {vecino, delta(subarbol del hijo)}.
    vector<vector<pair<int, ll>>> tree() const {
        vector<vector<pair<int, ll>>> g(tot);
        FER(u, 0, tot) {
            if (!alive[u]) continue;
            for (auto c : ch[u]) {
                if (!alive[c]) continue;
                g[u].pb({c, val[c]});
                g[c].pb({u, val[c]});
            }
        }
        return g;
    }

    // Conjuntos de todos los nodos internos vivos salvo la raiz (sin limpiar
    // puede incluir conjuntos que no son extremos).
    vector<vector<int>> subtree_sets() const {
        vector<vector<int>> res;
        FER(u, n, tot)
            if (alive[u] and u != root) res.pb(leaves(u));
        return res;
    }

    // Familia exacta de extremos (incluye singletons). Requiere clean = true.
    vector<vector<int>> extreme_sets() const {
        vector<vector<int>> res;
        if (n >= 2)
            FER(v, 0, n) res.pb(vector<int>(1, (int)v));
        FER(u, n, tot)
            if (alive[u] and u != root) res.pb(leaves(u));
        return res;
    }

    // Corte minimo global. Minimo de delta sobre todo nodo vivo salvo la raiz
    // (las hojas tambien cuentan: los singletons son cortes).
    ll min_cut() const {
        if (n <= 1) return 0;
        ll best = BIG_C;
        FER(u, 0, tot)
            if (alive[u] and u != root) best = min(best, val[u]);
        return best == BIG_C ? 0 : best;
    }
};
