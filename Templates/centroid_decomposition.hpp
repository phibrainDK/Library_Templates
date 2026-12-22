// Centroid decomposition: activar/desactivar vertices y distancia al activo mas lejano.
// Arbol sin pesos, vertices [0,n). query(u) devuelve -1 si no hay activos.
// LCA/dist O(1), preprocesamiento LCA O(n), CD build/memoria O(n log n).
// activate/deactivate/query O(log^2 n). Estado booleano, no multiset.
// Uso: CD global/static; cd.init(n); cd.add(a,b); cd.build(); luego operaciones.
// Un build por init. Para otro arbol, volver a llamar init(n).
// Conserva recursion en la construccion del CD; benchmarks con pila ilimitada.
// RMQ por bloques/mascaras: https://codeforces.com/blog/entry/78931
#pragma once
#include <bits/stdc++.h>
using namespace std;

typedef long long ll;
typedef vector<ll> vi;
typedef vector<pair<ll, ll>> vii;

#ifndef pb
#define pb push_back
#endif
#ifndef ff
#define ff first
#endif
#ifndef ss
#define ss second
#endif
#ifndef sz
#define sz(x) ll((x).size())
#endif
#ifndef FER
#define FER(i, a, b) for (int i = (int)(a); i < (int)(b); ++i)
#endif

struct CD {
    static constexpr ll inf = 2000000000LL;
    struct ST {
        ll n;
        vi t;
        inline void build(ll m) {
            n = m;
            vi().swap(t);
            t.resize(n << 1, -inf);
        }
        inline void modify(ll p, ll val) {
            for (t[p += n] = val; p >>= 1;) t[p] = max(t[p << 1], t[p << 1 | 1]);
        }
        inline ll query(ll l, ll r) {
            ll ans = -inf;
            for (l += n, r += n; l < r; l >>= 1, r >>= 1) {
                if (l & 1) ans = max(ans, t[l++]);
                if (r & 1) ans = max(t[--r], ans);
            }
            return ans;
        }
    } st;

    static constexpr ll MAXN = 200005;
    ll n = 0, cd_root = -1;
    vi graph[MAXN], adj[MAXN], nodes_distance;
    ll tsz[MAXN], par_cd[MAXN];
    ll d[MAXN], be[MAXN], poc;
    ll beg[MAXN], start[MAXN];
    vi euler, mask, rmq;
    ll block, blocks;

    // Nuevo arbol: descarta las aristas y el estado del anterior.
    inline void init(ll m) {
        assert(1 <= m and m < MAXN);
        FER(i, 0, n) graph[i].clear(), adj[i].clear();
        nodes_distance.clear();
        euler.clear(), mask.clear(), rmq.clear();
        st.t.clear(), st.n = 0;
        n = m, cd_root = -1, poc = 0;
    }
    inline void add(ll a, ll b) {
        graph[a].pb(b);
        graph[b].pb(a);
        adj[a].pb(b);
        adj[b].pb(a);
    }
    inline void dfs(ll u, ll pp) {
        tsz[u] = 1;
        for (auto xd : graph[u])
            if (xd != pp and par_cd[xd] == -1) dfs(xd, u), tsz[u] += tsz[xd];
    }
    inline void bfs(ll u, ll pp, ll dp) {
        be[u] = sz(euler), d[u] = dp;
        euler.pb(u);
        vii cur = {{u, pp}};
        vi nxt(n, 0);
        while (!cur.empty()) {
            u = cur.back().ff, pp = cur.back().ss;
            if (nxt[u] == sz(adj[u])) {
                cur.pop_back();
                if (!cur.empty()) euler.pb(cur.back().ff);
                continue;
            }
            auto xd = adj[u][nxt[u]++];
            if (xd == pp) continue;
            be[xd] = sz(euler), d[xd] = d[u] + 1;
            euler.pb(xd);
            cur.pb({xd, u});
        }
    }
    inline ll msb(ll x) { return 63 - __builtin_clzll(x); }
    inline ll best(ll a, ll b) { return d[euler[a]] <= d[euler[b]] ? a : b; }
    inline ll small(ll r, ll len) { return r - msb(mask[r] & ((1LL << len) - 1)); }
    inline void build_lca() {
        ll m = sz(euler), at = 0;
        block = msb(m) + 1, blocks = m / block;
        mask.resize(m);
        FER(i, 0, m) {
            at = (at << 1) & ((1LL << block) - 1);
            while (at and d[euler[i]] <= d[euler[i - __builtin_ctzll(at)]]) at &= at - 1;
            mask[i] = at |= 1;
        }
        rmq.resize(blocks * (msb(blocks) + 1));
        FER(i, 0, blocks) rmq[i] = small((i + 1) * block - 1, block);
        for (ll len = 2, j = 1; len <= blocks; len <<= 1, j++)
            FER(i, 0, blocks - len + 1)
                rmq[j * blocks + i] = best(rmq[(j - 1) * blocks + i], rmq[(j - 1) * blocks + i + (len >> 1)]);
    }
    inline ll lca(ll a, ll b) {
        ll l = be[a], r = be[b];
        if (l > r) swap(l, r);
        if (r - l + 1 <= block) return euler[small(r, r - l + 1)];
        ll ans = best(small(l + block - 1, block), small(r, block));
        ll x = l / block + 1, y = r / block - 1;
        if (x <= y) {
            ll j = msb(y - x + 1);
            ans = best(ans, best(rmq[j * blocks + x], rmq[j * blocks + y - (1LL << j) + 1]));
        }
        return euler[ans];
    }
    inline ll dist(ll a, ll b) {
        ll c = lca(a, b);
        return d[a] + d[b] - (d[c] << 1);
    }
    inline void centroid_dec(ll u, ll pp, ll sb, ll prev) {
        for (auto xd : graph[u])
            if (xd != pp and par_cd[xd] == -1 and (tsz[xd] << 1) > sb) {
                centroid_dec(xd, u, sb, prev);
                return;
            }
        par_cd[u] = prev;
        for (auto xd : graph[u])
            if (par_cd[xd] == -1) dfs(xd, -1), centroid_dec(xd, u, tsz[xd], u);
    }
    inline void run_bfs(ll u, ll pp, vi &tnt) {
        beg[u] = poc++;
        tnt.pb(u);
        par_cd[u] = pp, tsz[u] = 1;
        for (auto xd : graph[u])
            if (xd != pp) {
                vi cur;
                run_bfs(xd, u, cur);
                tsz[u] += tsz[xd];
                for (auto gg : cur) tnt.pb(gg);
            }
        start[u] = sz(nodes_distance);
        for (auto xd : tnt) {
            auto cur_distance = dist(xd, u);
            nodes_distance.pb(cur_distance);
        }
    }
    inline void activate_node(ll u) {
        ll node = u;
        while (u != -1) {
            auto index = start[u] + beg[node] - beg[u];
            auto val = nodes_distance[index];
            st.modify(index, val);
            u = par_cd[u];
        }
    }
    inline void deactivate_node(ll u) {
        ll node = u;
        while (u != -1) {
            auto index = start[u] + beg[node] - beg[u];
            st.modify(index, -inf);
            u = par_cd[u];
        }
    }
    inline ll query(ll u) {
        ll node = u;
        ll l = start[u];
        ll r = l + tsz[u];
        ll ans = st.query(l, r);
        while (par_cd[u] != -1) {
            auto pu = par_cd[u];
            auto l_u = start[pu], r_u = l_u + beg[u] - beg[pu];
            auto l_pu = r_u + tsz[u], r_pu = l_u + tsz[pu];
            auto dist_add = nodes_distance[l_u + beg[node] - beg[pu]];
            if (l_u < r_u) ans = max(ans, st.query(l_u, r_u) + dist_add);
            if (l_pu < r_pu) ans = max(ans, st.query(l_pu, r_pu) + dist_add);
            u = pu;
        }
        ans = max(ans, -1LL);
        return ans;
    }
    inline void build() {
        assert(1 <= n and n < MAXN);
        poc = 0;
        nodes_distance.clear();
        euler.clear();
        euler.reserve((n << 1) - 1);
        bfs(0, -1, 0);
        build_lca();
        FER(i, 0, n) par_cd[i] = -1;
        dfs(0, -1);
        centroid_dec(0, -1, n, -2);
        FER(i, 0, n) if (par_cd[i] == -2) {
            cd_root = i;
            break;
        }
        FER(i, 0, n) vi().swap(graph[i]);
        FER(i, 0, n) if (i != cd_root) graph[i].pb(par_cd[i]), graph[par_cd[i]].pb(i);
        vi cur;
        run_bfs(cd_root, -1, cur);
        st.build(sz(nodes_distance));
    }
};
