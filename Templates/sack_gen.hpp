#pragma once
// ---------- reusable persistent segment tree with lazy range add ----------
// Domain is [0, n). Each version is immutable; updates return a new root.
// Node stores sum, min, max and the indices (compressed positions) of the
// min and max. The lazy tag is a plain range add.

struct SegData {
    ll sum, mn, mx;
    int id_mn, id_mx, cnt_mn, cnt_mx;
    SegData(ll s = 0, ll m = INF, ll x = -INF, int im = -1, int ix = -1, int cnt_mn = 0, int cnt_mx = 0) : sum(s), mn(m), mx(x), id_mn(im), id_mx(ix), cnt_mn(cnt_mn), cnt_mx(cnt_mx) {}
};

struct SegLazy {
    ll add;
    SegLazy(ll a = 0) : add(a) {}
    bool id() const { return add == 0; }
};

inline SegData combine_data(const SegData &a, const SegData &b) {
    ll mn = min(a.mn, b.mn);
    ll mx = max(a.mx, b.mx);
    int id_mn = (a.mn <= b.mn) ? a.id_mn : b.id_mn;
    int id_mx = (a.mx >= b.mx) ? a.id_mx : b.id_mx;
    int cnt_mx = a.cnt_mx;
    int cnt_mn = a.cnt_mn;
    if (a.mx < b.mx)
        cnt_mx = b.cnt_mx;
    else if (a.mx == b.mx)
        cnt_mx += b.cnt_mx;
    if (a.mn > b.mn)
        cnt_mn = b.cnt_mn;
    else if (a.mn == b.mn)
        cnt_mn += b.cnt_mn;
    return SegData(a.sum + b.sum, mn, mx, id_mn, id_mx, cnt_mn, cnt_mx);
}

inline SegData apply_data(const SegData &d, const SegLazy &lz, ll len) {
    if (lz.id()) return d;
    return SegData(d.sum + lz.add * len, d.mn + lz.add, d.mx + lz.add, d.id_mn, d.id_mx, d.cnt_mn, d.cnt_mx);
}

inline SegLazy compose_lazy(const SegLazy &outer, const SegLazy &inner) { return SegLazy(outer.add + inner.add); }

struct PersistentSegTree {
    struct Node {
        SegData data;
        int l, r;
        SegLazy lz;
        bool has;
        Node(const SegData &d = SegData(), int L = 0, int R = 0, const SegLazy &lz_ = SegLazy(), bool h = false) : data(d), l(L), r(R), lz(lz_), has(h) {}
    };

    vector<Node> seg;
    ll n;

    PersistentSegTree(ll n_ = 0) { init(n_); }

    void init(ll n_) {
        n = n_;
        seg.clear();
        seg.reserve(1 << 22);
        seg.emplace_back();
    }

    inline int new_node(Node nd) {
        seg.push_back(std::move(nd));
        return (int)seg.size() - 1;
    }

    inline int clone(int id) { return new_node(seg[id]); }

    inline int make_lazy(int id, const SegLazy &lz, ll l, ll r) {
        if (lz.id()) return id;
        int nd = (id == 0) ? new_node(Node()) : clone(id);
        if (id == 0)
            seg[nd].data = SegData(lz.add * (r - l), lz.add, lz.add, -1, -1, (int)(r - l), (int)(r - l));
        else
            seg[nd].data = apply_data(seg[nd].data, lz, r - l);
        seg[nd].lz = compose_lazy(lz, seg[nd].lz);
        seg[nd].has = true;
        return nd;
    }

    inline void push(int id, ll l, ll r) {
        if (id == 0 or !seg[id].has) return;
        if (l + 1 == r) {
            seg[id].has = false;
            seg[id].lz = SegLazy();
            return;
        }
        ll mid = (l + r) >> 1;
        seg[id].l = make_lazy(seg[id].l, seg[id].lz, l, mid);
        seg[id].r = make_lazy(seg[id].r, seg[id].lz, mid, r);
        seg[id].has = false;
        seg[id].lz = SegLazy();
    }

    inline int new_parent(int L, int R) { return new_node(Node(combine_data(seg[L].data, seg[R].data), L, R)); }

    int update(int id, ll l, ll r, ll ql, ll qr, const SegLazy &lz) {
        if (qr <= l or r <= ql) return id;
        if (ql <= l and r <= qr) return make_lazy(id, lz, l, r);
        int nd = (id == 0) ? new_node(Node()) : clone(id);
        push(nd, l, r);
        ll mid = (l + r) >> 1;
        seg[nd].l = update(seg[nd].l, l, mid, ql, qr, lz);
        seg[nd].r = update(seg[nd].r, mid, r, ql, qr, lz);
        seg[nd].data = combine_data(seg[seg[nd].l].data, seg[seg[nd].r].data);
        seg[nd].lz = SegLazy();
        seg[nd].has = false;
        return nd;
    }

    int insert_point(int id, ll l, ll r, ll p, ll v) {
        if (l + 1 == r) {
            if (id == 0) return new_node(Node(SegData(v, v, v, (int)p, (int)p, 1, 1)));
            int nd = clone(id);
            SegData d = seg[nd].data;
            d.sum += v;
            d.mn += v;
            d.mx += v;
            seg[nd].data = d;
            return nd;
        }
        int nd = (id == 0) ? new_node(Node()) : clone(id);
        push(nd, l, r);
        ll mid = (l + r) >> 1;
        if (p < mid)
            seg[nd].l = insert_point(seg[nd].l, l, mid, p, v);
        else
            seg[nd].r = insert_point(seg[nd].r, mid, r, p, v);
        seg[nd].data = combine_data(seg[seg[nd].l].data, seg[seg[nd].r].data);
        seg[nd].lz = SegLazy();
        seg[nd].has = false;
        return nd;
    }

    SegData query(int id, ll l, ll r, ll ql, ll qr) {
        if (id == 0 or qr <= l or r <= ql) return SegData();
        if (ql <= l and r <= qr) return seg[id].data;
        push(id, l, r);
        ll mid = (l + r) >> 1;
        return combine_data(query(seg[id].l, l, mid, ql, qr), query(seg[id].r, mid, r, ql, qr));
    }

    // public wrappers
    inline int update(int root, ll l, ll r, ll v) { return update(root, 0, n, l, r, SegLazy(v)); }
    inline int insert_at(int root, ll p, ll v) { return insert_point(root, 0, n, p, v); }
    inline SegData query(int root, ll l, ll r) { return query(root, 0, n, l, r); }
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
    pst.init(M);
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
                        base = pst.insert_at(base, cval[w], 1);
                    }
                }
            base = pst.insert_at(base, cval[u], 1);
            root_subtree[u] = base;
            stk.pop_back();
        }
    }
}

inline ii query_subtree_value_range(ll u) {
    auto ans = pst.query(root_subtree[u], 0, pst.n);
    auto freq_mx = ans.cnt_mx;
    auto mx = ans.mx;
    return make_pair(mx, freq_mx);
}
