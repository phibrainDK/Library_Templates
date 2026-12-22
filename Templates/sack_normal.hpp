#pragma once
int n, q;
vi val;
vi sorted_vals;
ll M;
vvi adj;
vi tin, tout, tsz, heavy, par, euler;
vi cnt;
vi ans_m, ans_k;
int cur_mx = 0, cur_cnt = 0;
inline void add_vertex(int v, int delta) {
    int c = val[v];
    if (delta == 1) {
        cnt[c]++;
        if (cnt[c] > cur_mx) {
            cur_mx = cnt[c];
            cur_cnt = 1;
        } else if (cnt[c] == cur_mx) {
            cur_cnt++;
        }
    } else {
        cnt[c]--;
    }
}

inline void add_subtree(int u, int delta) {
    FER(i, tin[u], tout[u]) add_vertex(euler[i], delta);
    if (delta == -1) cur_mx = cur_cnt = 0;
}

struct DsuState {
    int u, state;
    bool keep;
};

void build_subtree_info() {
    tin.assign(n, 0);
    tout.assign(n, 0);
    tsz.assign(n, 0);
    heavy.assign(n, -1);
    par.assign(n, -1);
    euler.clear();
    euler.reserve(n);
    vii stk;
    stk.reserve(n);
    par[0] = -1;
    tin[0] = sz(euler);
    euler.pb(0);
    tsz[0] = 1;
    heavy[0] = -1;
    stk.pb({0, 0});
    while (!stk.empty()) {
        auto &[u, idx] = stk.back();
        if (idx < sz(adj[u])) {
            int v = (int)adj[u][idx++];
            if (v == par[u]) continue;
            par[v] = u;
            tin[v] = sz(euler);
            euler.pb(v);
            tsz[v] = 1;
            heavy[v] = -1;
            stk.pb({v, 0});
        } else {
            tout[u] = sz(euler);
            for (int v : adj[u])
                if (v != par[u]) {
                    tsz[u] += tsz[v];
                    if (heavy[u] == -1 or tsz[v] > tsz[heavy[u]]) heavy[u] = v;
                }
            stk.pop_back();
        }
    }
    cnt.assign(n + 1, 0);
    ans_m.assign(n, 0);
    ans_k.assign(n, 0);
    cur_mx = cur_cnt = 0;
    vector<DsuState> dsu_stk;
    dsu_stk.reserve(3 * n);
    dsu_stk.pb({0, 0, true});
    while (!dsu_stk.empty()) {
        DsuState cur = dsu_stk.back();
        dsu_stk.pop_back();
        int u = cur.u;
        if (cur.state == 0) {
            dsu_stk.pb({u, 1, cur.keep});
            for (int v : adj[u])
                if (v != par[u] and v != heavy[u]) dsu_stk.pb({v, 0, false});
        } else if (cur.state == 1) {
            dsu_stk.pb({u, 2, cur.keep});
            if (heavy[u] != -1) dsu_stk.pb({heavy[u], 0, true});
        } else {
            for (int v : adj[u])
                if (v != par[u] and v != heavy[u]) add_subtree(v, 1);
            add_vertex(u, 1);
            ans_m[u] = cur_mx;
            ans_k[u] = cur_cnt;
            if (!cur.keep) add_subtree(u, -1);
        }
    }
}
