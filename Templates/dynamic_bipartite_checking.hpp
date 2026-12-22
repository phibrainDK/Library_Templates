#pragma once
struct RollbackDSU {
    vi p, component_size, xr;
    vector<array<ll, 4>> hist;
    ll components, bad;
    RollbackDSU(ll n) : p(n), component_size(n, 1), xr(n), components(n), bad(0) { iota(all(p), 0); }
    inline pair<ll, ll> find(ll x) {
        ll z = 0;
        while (x != p[x]) {
            z ^= xr[x];
            x = p[x];
        }
        return {x, z};
    }

    inline bool unite(ll u, ll v) {
        auto [a, x] = find(u);
        auto [b, y] = find(v);
        if (a == b) {
            if ((x ^ y) == 1) {
                hist.pb({-1, 0, 0, 0});
            } else {
                hist.pb({-2, 0, 0, 0});
                bad++;
            }
            return bad == 0;
        }
        if (component_size[a] < component_size[b]) swap(a, b);
        hist.pb({b, a, component_size[a], xr[b]});
        p[b] = a;
        xr[b] = x ^ y ^ 1;
        component_size[a] += component_size[b];
        components--;
        return bad == 0;
    }
    inline ll snapshot() { return hist.size(); }
    inline void rollback(ll snap) {
        while ((ll)hist.size() > snap) {
            auto [child, parent, old_size, old_xr] = hist.back();
            hist.pop_back();
            if (child == -1) continue;
            if (child == -2) {
                bad--;
                continue;
            }
            p[child] = child;
            xr[child] = old_xr;
            component_size[parent] = old_size;
            components++;
        }
    }
    inline bool same(ll a, ll b) { return find(a).first == find(b).first; }
    inline ll size(ll x) { return component_size[find(x).first]; }
    inline ll count_components() { return components; }
    inline bool has_odd_cycle() { return bad > 0; }
    inline bool is_bipartite() { return bad == 0; }
};

struct Edge {
    ll u, v;
    bool operator<(const Edge &other) const { return tie(u, v) < tie(other.u, other.v); }
};

struct Interval {
    ll l, r;
    Edge edge;
};

struct ST {
    ll n;
    vector<vector<Interval>> t;
    inline void build(ll m) {
        n = m;
        vector<vector<Interval>>().swap(t);
        t.resize(n << 1);
    }
    inline void modify(ll l, ll r, Interval x) {
        for (l += n, r += n; l < r; l >>= 1, r >>= 1) {
            if (l & 1) t[l++].pb(x);
            if (r & 1) t[--r].pb(x);
        }
    }
    inline vi push(ll m) {
        RollbackDSU dsu(m);
        vi ans(n, 0);
        function<void(ll, RollbackDSU &)> dfs = [&](ll node, RollbackDSU &dsu) {
            auto i_state = dsu.snapshot();
            for (auto item : t[node]) {
                auto a = item.edge.u;
                auto b = item.edge.v;
                dsu.unite(a, b);
            }
            if (node >= n)
                ans[node - n] = dsu.is_bipartite();
            else {
                dfs(node << 1, dsu);
                dfs(node << 1 | 1, dsu);
            }
            dsu.rollback(i_state);
        };
        dfs(1, dsu);
        return ans;
    }
} st;
