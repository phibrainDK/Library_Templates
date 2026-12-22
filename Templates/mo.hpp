#pragma once
#include "mod_arithmetic.hpp"
#pragma push_macro("MOD")
#ifndef MOD
#define MOD 998244353
#endif
const ll MAXN = 250005, B = 500;
ll fact[MAXN], inv_num[MAXN];
ll block[MAXN / B + 1], cnt_block[MAXN / B + 1];

struct Mo {
    ll n, q;
    vi a, res;
    vector<int> cnt;
    vector<tuple<int, int, int, int>> queries;
    inline void add(ll i) {
        cnt[a[i]]++;
        block[a[i] / B] = mul(block[a[i] / B], cnt[a[i]], MOD);
        cnt_block[a[i] / B]++;
    }
    inline void rem(ll i) {
        block[a[i] / B] = mul(block[a[i] / B], inv_num[cnt[a[i]]], MOD);
        cnt_block[a[i] / B]--;
        cnt[a[i]]--;
    }
    Mo(ll n, ll max_val = -1) : n(n), cnt(max_val < 0 ? n + 1 : max_val + 1, 0) { a.assign(n, 0); }
    inline void add_query(int l, int r, int x) { queries.pb({l, r, x, (int)sz(queries)}); }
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
        FER(i, 0, n / B + 1) block[i] = 1;
        ll pw = 32 - __builtin_clz(n);
        vii ord(q);
        FER(i, 0, q) ord[i] = {hilbertOrder(get<0>(queries[i]), get<1>(queries[i]), pw, 0), i};
        sort(all(ord));
        ll L = 0, R = 0;
        for (auto &e : ord) {
            ll idx = e.ss;
            auto [l, r, x, index] = queries[idx];
            while (R < r) add(R++);
            while (L > l) add(--L);
            while (R > r) rem(--R);
            while (L < l) rem(L++);
            ll ans = 1, cnt_ans = 0;
            FER(i, 0, x / B) ans = mul(ans, block[i], MOD), cnt_ans += cnt_block[i];
            FER(i, (x / B) * B, x) ans = mul(ans, fact[cnt[i]], MOD), cnt_ans += cnt[i];
            res[index] = mul(fact[cnt_ans], bp(ans, MOD - 2, MOD), MOD);
        }
        return res;
    }
};
#pragma pop_macro("MOD")
