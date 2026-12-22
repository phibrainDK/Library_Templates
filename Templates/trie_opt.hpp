#pragma once
vi ar, p;
struct Trie {
    static constexpr ll B = 16;
    static constexpr uint32_t CM = (1u << 9) - 1;
    static constexpr uint32_t MN_SH = 18;
    static constexpr uint32_t BIT_SH = 26;
    vector<uint32_t> t;
    inline ll get_ch(ll u, ll b) { return (t[u] >> (9 * b)) & CM; }
    inline ll get_mn(ll u) { return (t[u] >> MN_SH) & 255u; }
    inline ll get_bit(ll u) { return (t[u] >> BIT_SH) & 31u; }
    inline void set_ch(ll u, ll b, ll v) {
        uint32_t sh = 9 * b;
        uint32_t mask = CM << sh;
        t[u] = (t[u] & ~mask) | ((uint32_t)v << sh);
    }
    inline uint32_t leaf(ll val, ll mn) { return (uint32_t)val | ((uint32_t)mn << MN_SH) | (16u << BIT_SH); }
    inline uint32_t internal(ll bit, ll mn, ll l, ll r) { return (uint32_t)l | ((uint32_t)r << 9) | ((uint32_t)mn << MN_SH) | ((uint32_t)bit << BIT_SH); }
    inline void build(ll x, ll k) {
        array<pair<uint16_t, uint8_t>, 256> a;
        ll u = x;
        FER(i, 0, k) {
            a[i] = {(uint16_t)(ar[u] ^ i), (uint8_t)i};
            u = p[u];
        }
        sort(a.begin(), a.begin() + k);
        ll m = 0;
        FER(i, 0, k) {
            if (m == 0 or a[i].ff != a[m - 1].ff) a[m++] = a[i];
        }
        t.clear();
        t.reserve(2 * m + 1);
        t.pb(0);
        t.pb(0);
        auto dfs = [&](auto &&self, ll l, ll r) -> ll {
            if (r - l == 1) {
                ll id = sz(t);
                t.pb(leaf(a[l].ff, a[l].ss));
                return id;
            }
            ll z = a[l].ff ^ a[r - 1].ff;
            ll bit = 31 - __builtin_clz((uint32_t)z);
            ll md = l;
            while (((a[md].ff >> bit) & 1) == 0) md++;
            ll L = self(self, l, md);
            ll R = self(self, md, r);
            ll mn = min(get_mn(L), get_mn(R));
            ll id = sz(t);
            t.pb(internal(bit, mn, L, R));
            return id;
        };
        ll root = dfs(dfs, 0, m);
        swap(t[1], t[root]);
    }
    inline ll query(ll val, ll pref) {
        if (get_mn(1) > pref) return -1;
        ll u = 1;
        while (get_bit(u) != 16) {
            ll bit = get_bit(u);
            ll b = ((val >> bit) & 1) ^ 1;
            ll nx = get_ch(u, b);
            if (nx and get_mn(nx) <= pref)
                u = nx;
            else
                u = get_ch(u, b ^ 1);
        }
        return ((ll)t[u] & 65535) ^ val;
    }
};
