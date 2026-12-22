#pragma once
/*
 * Persistent Dynamic Segment Tree with lazy propagation.
 * Domain: [0, MAXN) with MAXN = 1e18.
 * Nodes are created on demand (implicit / dynamic).
 *
 * Operations:
 *   1 l r i           -> split: new version = a_i[l .. r-1], rest is 0
 *   2 i j x y z       -> add: new version = a_j with a_i[x .. y-1] pasted at position z
 *   3 x               -> print sum of whole array of version x
 *
 * Version 0 is the initial array.
 */

#include <bits/stdc++.h>
using namespace std;

typedef long long ll;

const ll MAXN = (ll)1e18;
const ll persistent_mod  = 1000000007LL;

/* ---------- lazy affine tag: x -> a*x + b ---------- */
struct Lazy {
    ll a, b;
    Lazy(ll a_ = 1, ll b_ = 0) : a(a_), b(b_) {}
    bool id() const { return a == 1 && b == 0; }
};

inline Lazy compose(const Lazy& outer, const Lazy& inner) {
    // apply inner first, then outer
    return Lazy((outer.a * inner.a) % persistent_mod,
                (outer.a * inner.b + outer.b) % persistent_mod);
}

/* ---------- segment tree node ---------- */
struct Node {
    ll sum;      // sum on the node's interval
    int l, r;    // children indices
    Lazy lz;     // pending lazy
    bool has;    // is there pending lazy?
    Node(ll s = 0, int L = 0, int R = 0, Lazy lz_ = Lazy(), bool h = false)
        : sum(s), l(L), r(R), lz(lz_), has(h) {}
};

vector<Node> seg; // seg[0] is the null node (empty interval)

inline int new_node(const Node& nd) {
    seg.push_back(nd);
    return (int)seg.size() - 1;
}

inline int clone(int id) {
    return new_node(seg[id]);
}

inline ll apply_sum(ll old_sum, const Lazy& lz, ll len) {
    // sum of (a*x + b) over len elements = a*old_sum + b*len
    return (lz.a * old_sum + lz.b * (len % persistent_mod)) % persistent_mod;
}

/* make a persistent copy of node `id` with lazy `lz` applied on [l,r) */
inline int make_lazy(int id, const Lazy& lz, ll l, ll r) {
    if (lz.id()) return id;
    int nd = (id == 0) ? new_node(Node()) : clone(id);
    seg[nd].sum = apply_sum(seg[nd].sum, lz, r - l);
    seg[nd].lz  = compose(lz, seg[nd].lz);
    seg[nd].has = true;
    return nd;
}

inline void push(int id, ll l, ll r) {
    if (id == 0 || !seg[id].has) return;
    if (l + 1 == r) {
        seg[id].has = false;
        seg[id].lz  = Lazy();
        return;
    }
    ll mid = (l + r) >> 1;
    seg[id].l = make_lazy(seg[id].l, seg[id].lz, l, mid);
    seg[id].r = make_lazy(seg[id].r, seg[id].lz, mid, r);
    seg[id].has = false;
    seg[id].lz  = Lazy();
}

inline int new_parent(int l, int r) {
    ll s = seg[l].sum + seg[r].sum;
    if (s >= persistent_mod) s -= persistent_mod;
    return new_node(Node(s, l, r, Lazy(), false));
}

inline int new_leaf(ll val) {
    val %= persistent_mod;
    if (val < 0) val += persistent_mod;
    return new_node(Node(val, 0, 0, Lazy(), false));
}

/* ---------- basic persistent operations ---------- */
int update(int id, ll l, ll r, ll ql, ll qr, const Lazy& lz) {
    if (qr <= l || r <= ql) return id;
    if (ql <= l && r <= qr) return make_lazy(id, lz, l, r);
    push(id, l, r);
    ll mid = (l + r) >> 1;
    int left  = update(seg[id].l, l, mid, ql, qr, lz);
    int right = update(seg[id].r, mid, r, ql, qr, lz);
    return new_parent(left, right);
}

ll query(int id, ll l, ll r, ll ql, ll qr) {
    if (id == 0 || qr <= l || r <= ql) return 0;
    if (ql <= l && r <= qr) return seg[id].sum;
    push(id, l, r);
    ll mid = (l + r) >> 1;
    ll ans = query(seg[id].l, l, mid, ql, qr)
           + query(seg[id].r, mid, r, ql, qr);
    if (ans >= persistent_mod) ans -= persistent_mod;
    return ans;
}

/* extract tree[qs,qe) as a standalone subtree with relative structure.
   The returned root represents an interval of length (qe-qs), which can be
   interpreted as [0, qe-qs) in relative coordinates.                   */
int extract(int src, ll l, ll r, ll qs, ll qe) {
    if (src == 0 || qe <= l || r <= qs) return 0;
    if (qs <= l && r <= qe) return clone(src);
    push(src, l, r);
    ll mid = (l + r) >> 1;
    int left  = extract(seg[src].l, l, mid, qs, qe);
    int right = extract(seg[src].r, mid, r, qs, qe);
    return new_parent(left, right);
}

/* paste src[a,b) (relative source) onto dst[l,r) (absolute dest).
   We want dst[dl,dr) to become src shifted by dl.
   Invariant: b-a == r-l, i.e. src covers the same length as dst.      */
int paste_rec(int dst, int src, ll l, ll r, ll a, ll b, ll dl, ll dr) {
    if (src == 0) return dst; // pasting zeros changes nothing
    if (dr <= l || r <= dl) return dst;
    if (dl <= l && r <= dr) return clone(src);
    push(dst, l, r);
    if (l + 1 != r) push(src, a, b); // need children to recurse
    ll mid = (l + r) >> 1;
    ll mid_src = (a + b) >> 1; // == a + (mid-l) because b-a == r-l
    int left  = paste_rec(seg[dst].l, seg[src].l, l, mid, a, mid_src, dl, dr);
    int right = paste_rec(seg[dst].r, seg[src].r, mid, r, mid_src, b, dl, dr);
    return new_parent(left, right);
}

/* ---------- build initial array over [0, MAXN), values only in [0, n) ---------- */
int build_full(const vector<ll>& a, ll l, ll r, ll n) {
    if (r <= 0 || l >= n) return 0; // outside initial values
    if (l + 1 == r) return new_leaf(a[(size_t)l]);
    ll mid = (l + r) >> 1;
    int left  = build_full(a, l, mid, n);
    int right = build_full(a, mid, r, n);
    return new_parent(left, right);
}

/* ---------- version handling ---------- */
struct Version {
    int root;
    ll offset; // logical start inside the global [0, MAXN)
    ll len;    // logical length of this version
    ll total;  // sum of the whole logical array
};

vector<Version> ver;

Version do_split(const Version& v, ll l, ll r) {
    ll L = v.offset + l;
    ll R = v.offset + r;
    ll s = query(v.root, 0, MAXN, L, R);
    return {v.root, L, r - l, s};
}

Version do_add(const Version& i, const Version& j, ll x, ll y, ll z) {
    ll len = y - x;
    ll srcL = i.offset + x;
    ll srcR = i.offset + y;
    ll dstL = j.offset + z;
    ll dstR = j.offset + z + len;

    ll added = query(i.root, 0, MAXN, srcL, srcR);

    // only the part that overlaps the current logical window of j is "removed"
    ll remL = max(dstL, j.offset);
    ll remR = min(dstR, j.offset + j.len);
    ll removed = (remL < remR) ? query(j.root, 0, MAXN, remL, remR) : 0;

    int src_sub = extract(i.root, 0, MAXN, srcL, srcR);
    int new_root = paste_rec(j.root, src_sub, 0, MAXN, 0, len, dstL, dstR);

    ll new_total = (j.total - removed + added) % persistent_mod;
    if (new_total < 0) new_total += persistent_mod;

    ll new_len = max(j.len, z + len);
    return {new_root, j.offset, new_len, new_total};
}

/* ---------- I/O ---------- */
static inline ll read_ll() {
    ll x = 0;
    int c = getchar_unlocked();
    while (c <= ' ') c = getchar_unlocked();
    bool neg = false;
    if (c == '-') { neg = true; c = getchar_unlocked(); }
    for (; c >= '0' && c <= '9'; c = getchar_unlocked())
        x = x * 10 + (c - '0');
    return neg ? -x : x;
}
