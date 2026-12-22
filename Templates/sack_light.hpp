#pragma once
// ---------- lightweight persistent point segment tree ----------
// Stores only the maximum frequency and how many colors reach it.
// No lazy; point insertions only. Everything is int to save memory.

struct SegData {
    int mx, cnt_mx;
    SegData(int x = INT_MIN, int c = 0) : mx(x), cnt_mx(c) {}
};

inline SegData combine_data(const SegData &a, const SegData &b) {
    if (a.mx < b.mx) return b;
    if (a.mx > b.mx) return a;
    return SegData(a.mx, a.cnt_mx + b.cnt_mx);
}

struct PersistentSegTree {
    struct Node {
        SegData data;
        int l, r;
        Node(const SegData &d = SegData(), int L = 0, int R = 0) : data(d), l(L), r(R) {}
    };

    vector<Node> seg;
    int n;

    PersistentSegTree(int n_ = 0) { init(n_); }

    void init(int n_) {
        n = n_;
        seg.clear();
        seg.reserve(1 << 22);
        seg.emplace_back();
    }

    inline int new_node(Node nd) {
        seg.pb(move(nd));
        return (int)seg.size() - 1;
    }

    inline int clone(int id) {
        Node tmp = seg[id];
        return new_node(move(tmp));
    }

    inline int new_parent(int L, int R) { return new_node(Node(combine_data(seg[L].data, seg[R].data), L, R)); }

    int insert_point(int id, int l, int r, int p) {
        if (l + 1 == r) {
            if (id == 0) return new_node(Node(SegData(1, 1)));
            int nd = clone(id);
            seg[nd].data.mx++;
            return nd;
        }
        int nd = (id == 0) ? new_node(Node()) : clone(id);
        int mid = (l + r) >> 1;
        if (p < mid)
            seg[nd].l = insert_point(seg[nd].l, l, mid, p);
        else
            seg[nd].r = insert_point(seg[nd].r, mid, r, p);
        seg[nd].data = combine_data(seg[seg[nd].l].data, seg[seg[nd].r].data);
        return nd;
    }

    SegData query(int id, int l, int r, int ql, int qr) {
        if (id == 0 or qr <= l or r <= ql) return SegData();
        if (ql <= l and r <= qr) return seg[id].data;
        int mid = (l + r) >> 1;
        return combine_data(query(seg[id].l, l, mid, ql, qr), query(seg[id].r, mid, r, ql, qr));
    }

    inline int insert_at(int root, int p) { return insert_point(root, 0, n, p); }
    inline SegData query(int root, int l, int r) { return query(root, 0, n, l, r); }
};

// ---------- persistent subtree information ----------

int n, q;
vi val, cval;
vi sorted_vals;
ll M;
vvi adj;
vi tin, tout, tsz, heavy, par, euler, root_subtree;
PersistentSegTree pst;

void build_subtree_info() {
    pst.init((int)M);
    tin.assign(n, 0);
    tout.assign(n, 0);
    tsz.assign(n, 0);
    heavy.assign(n, -1);
    par.assign(n, -1);
    root_subtree.assign(n, 0);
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
            int h = heavy[u];
            int base = (h != -1) ? root_subtree[h] : 0;
            for (int v : adj[u])
                if (v != par[u] and v != h) {
                    FER(i, tin[v], tout[v]) {
                        int w = euler[i];
                        base = pst.insert_at(base, cval[w]);
                    }
                }
            base = pst.insert_at(base, cval[u]);
            root_subtree[u] = base;
            stk.pop_back();
        }
    }
}

inline ii query_subtree_value_range(ll u) {
    auto ans = pst.query(root_subtree[u], 0, pst.n);
    return make_pair(ans.mx, ans.cnt_mx);
}
