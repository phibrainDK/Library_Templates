#pragma once
struct T {
    ll nxt[2];
    ll mn;
    T() {
        nxt[0] = nxt[1] = 0;
        mn = INT_MAX;
    }
};

struct Trie {
    vector<T> t;
    ll idx;
    inline void build() {
        t.clear();
        t.pb(T());
        idx = 0;
    }
    inline void add(ll val) {
        ll cur = 0;
        t[cur].mn = min(t[cur].mn, (ll)idx);
        IFR(i, 15, 0) {
            ll b = (val >> i) & 1;
            if (!t[cur].nxt[b]) {
                t[cur].nxt[b] = sz(t);
                t.pb(T());
            }
            cur = t[cur].nxt[b];
            t[cur].mn = min(t[cur].mn, (ll)idx);
        }
        idx++;
    }
    inline ll query(ll val, ll pref) {
        ll cur = 0;
        ll ans = 0;
        if (t[cur].mn > pref) return -1;
        IFR(i, 15, 0) {
            ll b = (val >> i) & 1;
            ll x = b ^ 1;
            if (t[cur].nxt[x] and t[t[cur].nxt[x]].mn <= pref) {
                cur = t[cur].nxt[x];
                ans |= 1LL * x << i;
            } else {
                cur = t[cur].nxt[b];
                ans |= 1LL * b << i;
            }
        }
        return ans ^ val;
    }
};
