#pragma once
struct M {
    ll add, mn, mx, id;
    M(ll add = 0, ll mn = 0, ll mx = 0, ll id = 0) : add(add), mn(mn), mx(mx), id(id) {}
    inline void clear() { add = 0; }
};
struct ST {
    ll n;
    vector<M> lazy;
    inline M Op(M &a, M &b) {
        if (a.mn > b.mn) return M(0, b.mn, max(a.mx, b.mx), b.id);
        return M(0, a.mn, max(a.mx, b.mx), a.id);
    }
    inline void update_push(M laz, ll id, ll l, ll r) {
        if (laz.add == 0) return;
        ll mid = (l + r) >> 1;
        lazy[id].mn += laz.add;
        lazy[id].mx += laz.add;
        lazy[id].add += laz.add;
    }
    inline void push(ll id, ll l, ll r) {
        ll mid = (l + r) >> 1;
        update_push(lazy[id], id << 1, l, mid);
        update_push(lazy[id], id << 1 | 1, mid, r);
        lazy[id].clear();
    }
    inline void modify(ll x, ll y, M val, ll id, ll l, ll r) {
        if (x >= r or y <= l) return;
        if (x <= l and r <= y) {
            update_push(val, id, l, r);
            return;
        }
        push(id, l, r);
        ll mid = (l + r) >> 1;
        modify(x, y, val, id << 1, l, mid);
        modify(x, y, val, id << 1 | 1, mid, r);
        lazy[id] = Op(lazy[id << 1], lazy[id << 1 | 1]);
    }
    inline M query(ll x, ll y, ll id, ll l, ll r) {
        if (x >= r or y <= l) return M(0, INF, -INF, -1);
        if (x <= l and r <= y) return lazy[id];
        push(id, l, r);
        ll mid = (l + r) >> 1;
        auto L = query(x, y, id << 1, l, mid);
        auto R = query(x, y, id << 1 | 1, mid, r);
        return Op(L, R);
    }
    inline void builder(ll id, ll l, ll r) {
        if (l + 1 == r) {
            lazy[id] = M(0, 0, 0, l);
            lazy[id].clear();
            return;
        }
        ll mid = (l + r) >> 1;
        builder(id << 1, l, mid);
        builder(id << 1 | 1, mid, r);
        lazy[id] = Op(lazy[id << 1], lazy[id << 1 | 1]);
    }
    inline void build() {
        vector<M>().swap(lazy);
        lazy.resize(n << 2, M());
        builder(1, 0, n);
    }
} st_min;

struct STT {
    ll n;
    vi t;
    inline void build(ll m) {
        n = m;
        vi().swap(t);
        t.resize(n << 1, 0);
    }
    inline void modify(ll l, ll r, ll val) {
        for (l += n, r += n; l < r; l >>= 1, r >>= 1) {
            if (l & 1) t[l++] += val;
            if (r & 1) t[--r] += val;
        }
    }
    inline ll query(ll p) {
        ll ans = 0;
        for (p += n; p; p >>= 1) ans += t[p];
        return ans;
    }
} st;
