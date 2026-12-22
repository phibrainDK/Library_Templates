#pragma once
namespace SMANK {
struct T {
    int d = 0, c = 0;
    inline void right(const int *b, const int *cc, int m, int row) {
        if (b[c] < m ? cc[c] >= row : cc[c] < row) ++d;
        ++c;
    }
    inline void up(const int *a, const int *cr, int m, int row) {
        if (a[row] < m ? cr[row] >= c : cr[row] < c) --d;
    }
};
inline void dfs(int n, int *s, const int *a, const int *b) {
    if (n == 1) {
        s[0] = 0;
        return;
    }
    int *row_match = s, *col_match = s + n;
    int half = n / 2, other = n - half;
    int *a_low = s + 2 * n, *a_low_pos = a_low + half;
    int *a_high = a_low_pos + half, *a_high_pos = a_high + other;
    int *b_low = a_high_pos + other, *b_low_pos = b_low + half;
    int *b_high = b_low_pos + half, *b_high_pos = b_high + other;
    int low_a_count = 0, high_a_count = 0, low_b_count = 0, high_b_count = 0;
    for (int i = 0; i < n; ++i) {
        int x = a[i], y = b[i];
        if (x < half) {
            a_low[low_a_count] = x;
            a_low_pos[low_a_count++] = i;
        } else {
            a_high[high_a_count] = x - half;
            a_high_pos[high_a_count++] = i;
        }
        if (y < half) {
            b_low[low_b_count] = y;
            b_low_pos[low_b_count++] = i;
        } else {
            b_high[high_b_count] = y - half;
            b_high_pos[high_b_count++] = i;
        }
    }
    int *sub_match = s + 6 * n;
    dfs(half, sub_match, a_low, b_low);
    for (int i = 0; i < half; ++i) {
        int row = a_low_pos[i];
        int col = b_low_pos[sub_match[i]];
        row_match[row] = col;
        col_match[col] = row;
    }
    dfs(other, sub_match, a_high, b_high);
    for (int i = 0; i < other; ++i) {
        int row = a_high_pos[i];
        int col = b_high_pos[sub_match[i]];
        row_match[row] = col;
        col_match[col] = row;
    }
    T neg, pos;
    int current_row = n;
    while (current_row) {
        while (pos.c != n) {
            T candidate = pos;
            candidate.right(b, col_match, half, current_row);
            if (candidate.d) break;
            pos = candidate;
        }
        --current_row;
        neg.up(a, row_match, half, current_row);
        pos.up(a, row_match, half, current_row);
        while (neg.d) neg.right(b, col_match, half, current_row);
        if (neg.c > pos.c) row_match[current_row] = pos.c;
    }
}

inline vector<int> multiply(const vector<int> &a, const vector<int> &b) {
    int n = a.size();
    if (!n) return {};
    int cap = 1;
    for (int m = n; m > 1; m = (m + 1) / 2) cap += 6 * m;
    vector<int> s(cap + n);
    int *vec = s.data() + cap;
    for (int i = 0; i < n; ++i) vec[b[i]] = i;
    dfs(n, s.data(), a.data(), vec);
    s.resize(n);
    return s;
}
}  // namespace SMANK

inline vector<int> transform(vector<int> a) {
    int n = sz(a);
    if (n == 1) return {0, 1};
    int m = n / 2, k = n - m;
    vector<int> lo, hi, left, right;
    lo.reserve(m);
    left.reserve(m);
    hi.reserve(k);
    right.reserve(k);
    for (int i = 0; i < n; ++i) a[i] < m ? (lo.pb(a[i]), left.pb(i)) : (hi.pb(a[i] - m), right.pb(i));
    auto x = transform(move(lo));
    auto y = transform(move(hi));
    for (int &z : x) z = z < m ? left[z] : n + z - m;
    for (int &z : y) z = z < k ? right[z] : n + z - k;
    vector<int> p(2 * n), q(2 * n);
    iota(p.begin(), p.begin() + k, 0);
    for (int i = k; i < n; ++i) p[i] = k + x[i - k];
    iota(p.begin() + n, p.end(), k);
    copy_n(y.begin(), k, q.begin());
    iota(q.begin() + k, q.begin() + k + n, 0);
    iota(q.begin() + k + n, q.end(), k + n);
    int u = 0, v = 0;
    for (int i = 0; i < n; ++i) a[i] < m ? (p[n + i] = k + x[m + u++]) : (q[k + i] = y[k + v++]);
    return SMANK ::multiply(move(p), move(q));
}

struct ST {
    struct Node {
        ll l, r, sum;
        Node(ll l = 0, ll r = 0, ll sum = 0) : l(l), r(r), sum(sum) {}
    };
    vector<Node> t;
    vi rt;
    ll n;
    inline ll new_node(ll id) {
        t.pb(t[id]);
        return sz(t) - 1;
    }
    inline ll update(ll id, ll x, ll l, ll r) {
        ll u = new_node(id);
        ++t[u].sum;
        if (l + 1 == r) return u;
        ll mid = (l + r) >> 1;
        if (x < mid)
            t[u].l = update(t[u].l, x, l, mid);
        else
            t[u].r = update(t[u].r, x, mid, r);

        return u;
    }
    inline ll query(ll u, ll v, ll x, ll y, ll l, ll r) {
        if (r <= x or y <= l) return 0;
        if (x <= l and r <= y) return t[u].sum - t[v].sum;
        ll mid = (l + r) >> 1;
        return query(t[u].l, t[v].l, x, y, l, mid) + query(t[u].r, t[v].r, x, y, mid, r);
    }
    inline void build(const vi &a) {
        n = sz(a);
        t.pb(Node());
        rt.pb(0);
        FER(i, 0, n) rt.pb(update(rt.back(), a[i], 1, n + 1));
    }
    inline ll get(ll l, ll r, ll x, ll y) { return query(rt[r], rt[l], x, y, 1, n + 1); }
} st;
