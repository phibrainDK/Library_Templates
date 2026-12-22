// Extreme sets tree (Cen-Li-Panigrahi, SODA'22, seccion 2).
//
// Un conjunto no vacio X subset V es "extremo" si para todo subconjunto propio
// no vacio Y subset X se cumple delta(Y) > delta(X). Los extremos forman una
// familia laminar: se representan como un arbol cuyas hojas son los vertices
// de V y cuyos subarboles propios son exactamente los conjuntos extremos
// (los singletons siempre son extremos).
//
// Fase 1: divide & conquer. En cada subproblema (grafo contraido) se saca un
//   arbol de Gomory-Hu y se elige X = componente balanceada de un bosque de
//   umbral (equivale al complemento de un Cut Threshold). Se recursa
//   contrayendo X y V\X. La perturbacion w' = m*N*w + r (N = m*n^4) hace que
//   los pesos del Gomory-Hu sean distintos y siempre exista X balanceada.
// Fase 2: postorder. Se conserva un nodo y si delta(V(y)) es estrictamente
//   menor que la de todos sus hijos actuales; si no, se borra y sus hijos se
//   reenganchan al padre. delta se recalcula con los pesos ORIGINALES w.
//
// Uso:
//   ExtremeSetsTree est;
//   est.build(n, edges);          // edges: {u, v, w} 0-based, w >= 0
//   // est.build(n, edges, seed)  // seed != 0 => perturbacion reproducible
//   // Nodos 0..n-1 = hojas (vertices originales); cada hoja es el extremo {v}.
//   // Nodos >= n vivos = conjuntos extremos no triviales (el root es V).
//   est.root, est.par[u], est.ch[u], est.val[u], est.alive[u]
//   est.leaves(u)                 // vertices originales del subarbol de u
//   est.extreme_sets()            // todos los extremos (incluye singletons)
//
// Complejidad: O(n log n) maxflows en total (un Gomory-Hu por subproblema) y
// O(m log n) trabajo extra. Pensado para n chico/mediano (hasta unos miles).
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
using i128 = __int128_t;

struct ExtremeSetsTree {
    struct Edge {
        int u, v;
        ll w;
    };
    struct WEdge {
        int u, v;
        i128 w;
    };

    static constexpr int BASE = 10;

    int n = 0, root = -1, tot = 0;
    vector<int> par;
    vector<vector<int>> ch;
    vector<ll> val;
    vector<char> alive;

    static i128 BIG() { return (i128)1 << 125; }

    struct Dinic {
        struct E {
            int to, rev;
            i128 cap;
        };
        int n;
        vector<vector<E>> g;
        vector<int> lvl, it;
        Dinic(int n_) : n(n_), g(n), lvl(n), it(n) {}
        void add_undirected(int u, int v, i128 c) {
            g[u].push_back({v, sz(g[v]), c});
            g[v].push_back({u, sz(g[u]) - 1, c});
        }
        bool bfs(int s, int t) {
            fill(all(lvl), -1);
            queue<int> q;
            lvl[s] = 0;
            q.push(s);
            while (!q.empty()) {
                int v = q.front();
                q.pop();
                for (auto &e : g[v])
                    if (e.cap > 0 and lvl[e.to] < 0) {
                        lvl[e.to] = lvl[v] + 1;
                        q.push(e.to);
                    }
            }
            return lvl[t] >= 0;
        }
        i128 dfs(int v, int t, i128 f) {
            if (v == t) return f;
            for (int &i = it[v]; i < sz(g[v]); ++i) {
                E &e = g[v][i];
                if (e.cap <= 0 or lvl[e.to] != lvl[v] + 1) continue;
                i128 got = dfs(e.to, t, min(f, e.cap));
                if (got > 0) {
                    e.cap -= got;
                    g[e.to][e.rev].cap += got;
                    return got;
                }
            }
            return 0;
        }
        i128 maxflow(int s, int t) {
            i128 res = 0;
            while (bfs(s, t)) {
                fill(all(it), 0);
                while (true) {
                    i128 f = dfs(s, t, BIG());
                    if (f == 0) break;
                    res += f;
                }
            }
            return res;
        }
        vector<char> reachable(int s) {
            vector<char> vis(n, 0);
            queue<int> q;
            q.push(s);
            vis[s] = 1;
            while (!q.empty()) {
                int v = q.front();
                q.pop();
                for (auto &e : g[v])
                    if (e.cap > 0 and !vis[e.to]) {
                        vis[e.to] = 1;
                        q.push(e.to);
                    }
            }
            return vis;
        }
    };

    struct DSU {
        vector<int> p, cnt;
        DSU(int n_ = 0) : p(n_), cnt(n_, 1) { iota(all(p), 0); }
        int find(int x) {
            while (p[x] != x) x = p[x] = p[p[x]];
            return x;
        }
        void unite(int a, int b) {
            a = find(a);
            b = find(b);
            if (a == b) return;
            if (cnt[a] < cnt[b]) swap(a, b);
            p[b] = a;
            cnt[a] += cnt[b];
        }
    };

    int new_node() {
        par.pb(-1);
        ch.pb({});
        val.pb(0);
        alive.pb(1);
        return tot++;
    }

    // Arbol de Gomory-Hu (Gusfield). Pesos i128; grafo conexo.
    void gomory_hu(int k, const vector<WEdge> &es, vector<int> &gp, vector<i128> &gc) {
        gp.assign(k, 0);
        gc.assign(k, 0);
        FER(s0, 1, k) {
            int t = gp[s0];
            Dinic din(k);
            for (auto &e : es) din.add_undirected(e.u, e.v, e.w);
            i128 f = din.maxflow(s0, t);
            vector<char> vis = din.reachable(s0);
            gc[s0] = f;
            FER(i, s0 + 1, k) if (gp[i] == t and vis[i]) gp[i] = s0;
            if (t != 0 and vis[gp[t]]) {
                gp[s0] = gp[t];
                gp[t] = s0;
                swap(gc[s0], gc[t]);
            }
        }
    }

    // X = componente balanceada (k/4 <= |X| < k/2) de un bosque de umbral.
    vector<char> pick_X(int k, const vector<int> &gp, const vector<i128> &gc) {
        vector<pair<i128, pair<int, int>>> es;
        FER(i, 1, k) es.pb({gc[i], {i, gp[i]}});
        sort(all(es), [](const auto &a, const auto &b) {
            if (a.first != b.first) return a.first > b.first;
            return a.second < b.second;
        });
        DSU d(k);
        for (auto &it : es) {
            int a = it.second.first, b = it.second.second;
            if (d.find(a) == d.find(b)) continue;
            d.unite(a, b);
            int r = d.find(a);
            if (4 * d.cnt[r] >= k) {
                vector<char> inX(k, 0);
                FER(v, 0, k) if (d.find(v) == r) inX[v] = 1;
                return inX;
            }
        }
        vector<char> inX(k, 0);
        inX[0] = 1;
        return inX;
    }

    // Remapea vertices y fusiona aristas paralelas.
    vector<WEdge> remap_merge(const vector<WEdge> &es, const vector<int> &mp) {
        vector<WEdge> r;
        for (auto &e : es) {
            int a = mp[e.u], b = mp[e.v];
            if (a == b) continue;
            if (a > b) swap(a, b);
            r.pb({a, b, e.w});
        }
        sort(all(r), [](const WEdge &a, const WEdge &b) {
            if (a.u != b.u) return a.u < b.u;
            return a.v < b.v;
        });
        vector<WEdge> res;
        for (auto &e : r) {
            if (!res.empty() and res.back().u == e.u and res.back().v == e.v)
                res.back().w += e.w;
            else
                res.pb(e);
        }
        return res;
    }

    // Fuerza bruta para |V| <= BASE, con los pesos perturbados W'.
    int build_brute(int k, const vector<WEdge> &es, const vector<int> &leafnode, vector<int> &leaf_of) {
        leaf_of.resize(k);
        FER(v, 0, k) leaf_of[v] = leafnode[v];
        if (k == 1) return leafnode[0];
        vector<vector<i128>> adj(k, vector<i128>(k, 0));
        for (auto &e : es) {
            adj[e.u][e.v] += e.w;
            adj[e.v][e.u] += e.w;
        }
        vector<i128> deg(k, 0);
        FER(v, 0, k) FER(u, 0, k) deg[v] += adj[v][u];
        int FULL = (1 << k) - 1;
        vector<i128> cut(FULL + 1, 0), mn(FULL + 1, BIG());
        FER(S, 1, FULL + 1) {
            int v = __builtin_ctz(S);
            int P = S ^ (1 << v);
            i128 sum = 0;
            FER(u, 0, k) if ((P >> u) & 1) sum += adj[v][u];
            cut[S] = cut[P] + deg[v] - 2 * sum;
            i128 best = cut[S];
            FER(u, 0, k) if ((S >> u) & 1) best = min(best, mn[S ^ (1 << u)]);
            mn[S] = best;
        }
        vector<int> cand;
        FER(S, 1, FULL) {
            if (__builtin_popcount(S) < 2) continue;
            i128 mp = BIG();
            FER(u, 0, k) if ((S >> u) & 1) mp = min(mp, mn[S ^ (1 << u)]);
            if (cut[S] < mp) cand.pb(S);
        }
        vector<int> nd(FULL + 1, -1);
        for (auto S : cand) nd[S] = new_node();
        sort(all(cand), [](int a, int b) {
            return __builtin_popcount(a) < __builtin_popcount(b);
        });
        int rt = new_node();
        for (auto S : cand) {
            int p = rt, bestp = INT_MAX;
            for (auto T : cand) {
                if (T == S or (S & ~T) != 0) continue;
                int pc = __builtin_popcount(T);
                if (pc < bestp) {
                    bestp = pc;
                    p = nd[T];
                }
            }
            ch[p].pb(nd[S]);
            par[nd[S]] = p;
        }
        FER(v, 0, k) {
            int p = rt, bestp = INT_MAX;
            for (auto T : cand) {
                if (((T >> v) & 1) == 0) continue;
                int pc = __builtin_popcount(T);
                if (pc < bestp) {
                    bestp = pc;
                    p = nd[T];
                }
            }
            int lf = leafnode[v];
            ch[p].pb(lf);
            par[lf] = p;
        }
        return rt;
    }

    int rec(int k, const vector<WEdge> &es, const vector<int> &leafnode, vector<int> &leaf_of) {
        if (k <= BASE) return build_brute(k, es, leafnode, leaf_of);
        vector<int> gp;
        vector<i128> gc;
        gomory_hu(k, es, gp, gc);
        vector<char> inX = pick_X(k, gp, gc);

        // Subproblema con X contraido (vertice local 0).
        vector<int> mapX(k);
        int kx = 1;
        FER(v, 0, k) mapX[v] = inX[v] ? 0 : kx++;
        vector<int> lnX(kx);
        int phX = new_node();
        lnX[0] = phX;
        FER(v, 0, k) if (!inX[v]) lnX[mapX[v]] = leafnode[v];
        vector<WEdge> esX = remap_merge(es, mapX);
        vector<int> lofX;
        int rootX = rec(kx, esX, lnX, lofX);

        // Subproblema con Y = V\X contraido.
        vector<int> mapY(k);
        int ky = 1;
        FER(v, 0, k) mapY[v] = inX[v] ? ky++ : 0;
        vector<int> lnY(ky);
        int phY = new_node();
        lnY[0] = phY;
        FER(v, 0, k) if (inX[v]) lnY[mapY[v]] = leafnode[v];
        vector<WEdge> esY = remap_merge(es, mapY);
        vector<int> lofY;
        int rootY = rec(ky, esY, lnY, lofY);

        // Combinar: descartar la hoja de Y y reemplazar la hoja X.
        int cX = lofX[0], cY = lofY[0];
        int pX = par[cX], pY = par[cY];
        auto erase_child = [&](int p, int c) {
            auto &v = ch[p];
            FER(i, 0, sz(v)) if (v[i] == c) {
                v.erase(v.begin() + i);
                return;
            }
        };
        erase_child(pY, cY);
        par[cY] = -1;
        erase_child(pX, cX);
        par[cX] = -1;
        ch[pX].pb(rootY);
        par[rootY] = pX;

        leaf_of.resize(k);
        FER(v, 0, k) leaf_of[v] = inX[v] ? lofY[mapY[v]] : lofX[mapX[v]];
        return rootX;
    }

    vector<Edge> orig;

    void build(int n_, const vector<Edge> &edges, unsigned long long seed = 0) {
        n = n_;
        root = -1;
        tot = 0;
        par.clear();
        ch.clear();
        val.clear();
        alive.clear();
        orig.clear();
        if (n <= 0) return;
        for (auto &e : edges)
            if (e.u != e.v and e.u >= 0 and e.u < n and e.v >= 0 and e.v < n) orig.pb(e);
        int m = sz(orig);
        mt19937_64 rng(seed ? seed : chrono::steady_clock::now().time_since_epoch().count());
        i128 N = (i128)m * n * n * n * n;
        if (N < 1) N = 1;
        // Tope para que m*N*w + r no desborde i128.
        ll maxw = 1;
        for (auto &e : orig) maxw = max(maxw, e.w);
        i128 lim = ((i128)1 << 126) / ((i128)m * maxw + 1);
        if (lim < 1) lim = 1;
        if (N > lim) N = lim;
        auto rnd128 = [&]() -> i128 {
            unsigned __int128 x = 0;
            FER(i, 0, 4) x = (x << 32) ^ (unsigned __int128)(unsigned long long)(rng() & 0xffffffffULL);
            return (i128)(x >> 1);
        };
        vector<WEdge> all;
        for (auto &e : orig) {
            i128 r = (i128)(rnd128() % N) + 1;
            i128 W = (i128)m * N * (i128)e.w + r;
            all.pb({e.u, e.v, W});
        }

        FER(i, 0, n) {
            par.pb(-1);
            ch.pb({});
            val.pb(0);
            alive.pb(1);
        }
        tot = n;

        DSU d(n);
        for (auto &e : orig) d.unite(e.u, e.v);
        vector<int> cid(n, -1);
        int nc = 0;
        FER(i, 0, n) {
            int r = d.find(i);
            if (cid[r] < 0) cid[r] = nc++;
        }
        vector<vector<int>> comp(nc);
        FER(i, 0, n) comp[cid[d.find(i)]].pb(i);
        vector<vector<WEdge>> ce(nc);
        for (auto &e : all) ce[cid[d.find(e.u)]].pb(e);

        vector<int> roots;
        vector<int> mp(n, -1);
        FER(c, 0, nc) {
            int k = sz(comp[c]);
            vector<int> leafnode(k);
            FER(i, 0, k) {
                int v = comp[c][i];
                mp[v] = i;
                leafnode[i] = v;
            }
            vector<WEdge> es;
            for (auto &e : ce[c]) es.pb({mp[e.u], mp[e.v], e.w});
            vector<int> lof;
            roots.pb(rec(k, es, leafnode, lof));
        }
        if (sz(roots) == 1) {
            root = roots[0];
        } else {
            root = new_node();
            for (auto r : roots) {
                ch[root].pb(r);
                par[r] = root;
            }
        }
        phase2();
    }

    void phase2() {
        int LOG = 1;
        while ((1LL << LOG) <= tot) ++LOG;
        vector<int> dep(tot, 0), order;
        order.reserve(tot);
        vector<vector<int>> up(LOG, vector<int>(tot, -1));
        vector<int> st;
        st.pb(root);
        up[0][root] = root;
        while (!st.empty()) {
            int v = st.back();
            st.pop_back();
            order.pb(v);
            for (auto c : ch[v]) {
                dep[c] = dep[v] + 1;
                up[0][c] = v;
                st.pb(c);
            }
        }
        FER(j, 1, LOG) FER(v, 0, tot) {
            int m = up[j - 1][v];
            up[j][v] = (m < 0 ? -1 : up[j - 1][m]);
        }
        auto lca = [&](int a, int b) {
            if (dep[a] < dep[b]) swap(a, b);
            int dif = dep[a] - dep[b];
            FER(j, 0, LOG) if ((dif >> j) & 1) a = up[j][a];
            if (a == b) return a;
            for (int j = LOG - 1; j >= 0; --j)
                if (up[j][a] != up[j][b]) {
                    a = up[j][a];
                    b = up[j][b];
                }
            return up[0][a];
        };

        vector<i128> add(tot, 0);
        for (auto &e : orig) {
            int l = lca(e.u, e.v);
            add[e.u] += e.w;
            add[e.v] += e.w;
            add[l] -= 2 * (i128)e.w;
        }
        for (int i = sz(order) - 1; i >= 0; --i) {
            int v = order[i];
            i128 s = add[v];
            for (auto c : ch[v]) s += (i128)val[c];
            val[v] = (ll)s;
        }

        alive.assign(tot, 0);
        function<void(int)> dfs = [&](int y) {
            vector<int> nc;
            for (auto c : ch[y]) {
                dfs(c);
                if (alive[c])
                    nc.pb(c);
                else
                    for (auto g : ch[c]) nc.pb(g);
            }
            ch[y] = nc;
            bool ok = true;
            if (y != root) {
                // Un nodo interno sin hojas reales (solo placeholders) no representa
                // ningun conjunto; se descarta. Evita extremos vacios.
                if (y >= n and nc.empty()) ok = false;
                for (auto c : nc)
                    if (val[c] <= val[y]) {
                        ok = false;
                        break;
                    }
            }
            if (!ok) {
                alive[y] = 0;
                return;
            }
            alive[y] = 1;
            for (auto c : nc) par[c] = y;
        };
        dfs(root);
        par[root] = -1;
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

    vector<vector<int>> extreme_sets() const {
        vector<vector<int>> res;
        // Los singletons son siempre extremos (para n = 1, V no es propio).
        if (n >= 2)
            FER(v, 0, n) res.pb({v});
        FER(u, n, tot) if (alive[u] and u != root) res.pb(leaves(u));
        return res;
    }
};
