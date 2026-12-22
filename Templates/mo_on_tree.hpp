#pragma once
struct RMQ {
    static constexpr int B = 30;
    static constexpr uint32_t FULL_MASK = (1u << B) - 1;

    const vi *values = nullptr;
    int n = 0, blocks = 0;
    vector<uint32_t> mask;
    vector<int> table;

    inline int op(int left, int right) const { return (*values)[left] < (*values)[right] ? left : right; }
    inline int msb(uint32_t value) const { return 31 - __builtin_clz(value); }
    inline int small(int right, int length = B) const {
        uint32_t window = mask[right] & ((1u << length) - 1);
        return right - msb(window);
    }

    inline void build(const vi &input) {
        values = &input;
        n = sz(input);
        mask.assign(n, 0);
        if (!n) {
            blocks = 0;
            table.clear();
            return;
        }
        uint32_t current_mask = 0;
        FER(i, 0, n) {
            current_mask = (current_mask << 1) & FULL_MASK;
            while (current_mask and op(i, i - msb(current_mask & -current_mask)) == i) current_mask &= current_mask - 1;
            mask[i] = current_mask |= 1;
        }
        blocks = n / B;
        if (!blocks) {
            table.clear();
            return;
        }
        int levels = 1;
        while ((1 << levels) <= blocks) ++levels;
        table.assign(blocks * levels, 0);
        FER(i, 0, blocks) table[i] = small(B * i + B - 1);
        for (int level = 1; (1 << level) <= blocks; ++level) {
            int length = 1 << level, half = length >> 1;
            FER(i, 0, blocks - length + 1) { table[blocks * level + i] = op(table[blocks * (level - 1) + i], table[blocks * (level - 1) + i + half]); }
        }
    }

    inline int query_index(int left, int right) const {
        int length = right - left + 1;
        if (length <= B) return small(right, length);
        int answer = op(small(left + B - 1), small(right));
        int first_block = left / B + 1, last_block = right / B - 1;
        if (first_block <= last_block) {
            int level = msb(last_block - first_block + 1);
            answer = op(answer, op(table[blocks * level + first_block], table[blocks * level + last_block - (1 << level) + 1]));
        }
        return answer;
    }
};

struct LCA {
    vi first, euler, edep, tin, tout, dfs_path;
    RMQ rmq;

    void dfs(const vvi &g, int u, int p, int d) {
        first[u] = sz(euler);
        tin[u] = sz(dfs_path);
        dfs_path.pb(u);
        euler.pb(u);
        edep.pb(d);
        for (int v : g[u]) {
            if (v == p) continue;
            dfs(g, v, u, d + 1);
            euler.pb(u);
            edep.pb(d);
        }
        tout[u] = sz(dfs_path);
        dfs_path.pb(u);
    }

    void build(const vvi &g, int root) {
        int n = sz(g);
        first.assign(n, -1);
        tin.assign(n, 0);
        tout.assign(n, 0);
        dfs_path.clear();
        euler.clear();
        edep.clear();
        dfs(g, root, -1, 0);
        rmq.build(edep);
    }

    int query(int u, int v) const {
        int l = first[u], r = first[v];
        if (l > r) swap(l, r);
        return euler[rmq.query_index(l, r)];
    }
} lca;

const ll B = 650;

struct Q {
    ll u, v, a, b, l, r, c;
    Q() {}
    Q(ll u, ll v, ll a, ll b, ll l, ll r, ll c) : u(u), v(v), a(a), b(b), l(l), r(r), c(c) {}
};

struct Mo {
    ll n, q;
    vi a, res;
    vector<int> cnt, freq, cnt_freq, cnt_block;
    vector<Q> queries;
    inline void upd_val(int x, int delta) {
        int f = freq[x];
        if (f) cnt_freq[f]--, cnt_block[f / B]--;
        freq[x] += delta;
        if (freq[x]) cnt_freq[freq[x]]++, cnt_block[freq[x] / B]++;
    }
    inline void add(ll i) {
        int node = lca.dfs_path[i];
        if (++cnt[node] & 1)
            upd_val(a[node], 1);
        else
            upd_val(a[node], -1);
    }

    inline void rem(ll i) {
        int node = lca.dfs_path[i];
        if (--cnt[node] & 1)
            upd_val(a[node], 1);
        else
            upd_val(a[node], -1);
    }
    Mo(ll n, ll max_val = -1) : n(n), cnt(max_val < 0 ? n + 1 : max_val + 1, 0) { a.assign(n, 0); }
    inline void add_query(int u, int v, int x, int y) {
        if (lca.tin[u] > lca.tin[v]) swap(u, v);
        int c = lca.query(u, v);
        c == u ? queries.pb(Q(u, v, x, y, lca.tin[u], lca.tin[v] + 1, -1)) : queries.pb(Q(u, v, x, y, lca.tout[u], lca.tin[v] + 1, c));
    }
    static ll hilbertOrder(ll x, ll y, ll pw, ll rot) {
        if (pw == 0) return 0;
        static const ll rd[4] = {3, 0, 0, 1};
        ll h = 1 << (pw - 1);
        ll seg = (x < h) ? ((y < h) ? 0 : 3) : ((y < h) ? 1 : 2);
        seg = (seg + rot) & 3;
        ll sub = 1LL << (2 * pw - 2);
        ll add = hilbertOrder(x & (h - 1), y & (h - 1), pw - 1, (rot + rd[seg]) & 3);
        return seg * sub + ((seg == 1 or seg == 2) ? add : (sub - add - 1));
    }

    inline vi solve() {
        q = sz(queries);
        res.assign(q, 0);
        freq.assign(n + 1, 0);
        cnt_freq.assign(n + 1, 0);
        cnt_block.assign(n / B + 2, 0);
        ll pw = 32 - __builtin_clz(n);
        vii ord(q);
        FER(i, 0, q) {
            auto [u, v, a, b, l, r, c] = queries[i];
            ord[i] = {hilbertOrder(l, r, pw, 0), i};
        }
        sort(all(ord));
        ll L = 0, R = 0;
        for (auto &e : ord) {
            ll idx = e.ss;
            auto [u, v, aa, bb, l, r, c] = queries[idx];
            while (R < r) add(R++);
            while (L > l) add(--L);
            while (R > r) rem(--R);
            while (L < l) rem(L++);
            ll ans = 0, lo = max(aa, 1LL), hi = min(bb, n);
            if (c != -1) upd_val(a[c], 1);
            while (lo <= hi and lo % B) ans += cnt_freq[lo++];
            while (lo + B - 1 <= hi) ans += cnt_block[lo / B], lo += B;
            while (lo <= hi) ans += cnt_freq[lo++];
            if (c != -1) upd_val(a[c], -1);
            res[idx] = ans;
        }
        return res;
    }
};
