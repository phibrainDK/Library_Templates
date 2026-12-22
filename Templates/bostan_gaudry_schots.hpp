#pragma once
#include "mod_arithmetic.hpp"
#include "fft.hpp"
ll bgs_mod;

inline bool is_zero(const vi &x) { return x.empty(); }
inline vi operator*(const vi &a, const vi &b) {
    if (is_zero(a) or is_zero(b)) return {};
    vi C;
    FFT::multiply_with_big_modulo(a, b, C, bgs_mod);
    while (sz(C) and !C.back()) C.pop_back();
    return C;
}
inline vi operator-(vi a, vi b) {
    ll n = max(sz(a), sz(b));
    vi ans(n);
    a.resize(n, 0);
    b.resize(n, 0);
    FER(i, 0, n) ans[i] = add(a[i], b[i], bgs_mod);
    while (sz(ans) and !ans.back()) ans.pop_back();
    return ans;
}
inline vi operator*(const vi a, const ll &x) {
    ll n = sz(a);
    vi ans(n);
    FER(i, 0, n) ans[i] = mul(ans[i], x, bgs_mod);
    return ans;
}

// bgs
inline vi extend4(const vi &P) {
    ll d = sz(P) - 1;
    // Factorial inverses: O(d), with only one modular exponentiation.
    vi fact(d + 1), ifact(d + 1);
    fact[0] = 1;
    FER(i, 1, d + 1)
    fact[i] = mul(fact[i - 1], i, bgs_mod);
    ifact[d] = bp(fact[d], bgs_mod - 2, bgs_mod);
    IFR(i, d, 1)
    ifact[i - 1] = mul(ifact[i], i, bgs_mod);
    // Barycentric interpolation coefficients.
    vi U(d + 1);
    FER(i, 0, d + 1) {
        U[i] = mul(P[i], mul(ifact[i], ifact[d - i], bgs_mod), bgs_mod);
        if ((d - i) & 1) U[i] = U[i] ? bgs_mod - U[i] : 0;
    }
    // Modular inverses: iv[i] = 1/i.
    ll mx = 4 * d + 3;
    vi iv(mx + 1);
    iv[1] = 1;
    FER(i, 2, mx + 1)
    iv[i] = rem(0, mul(bgs_mod / i, iv[bgs_mod % i], bgs_mod), bgs_mod);
    vi E = P;
    E.reserve(4 * d + 4);
    // Three consecutive shifts.
    FER(t, 0, 3) {
        ll base = t * (d + 1) + 1;
        vi V(2 * d + 1);
        FER(j, 0, 2 * d + 1)
        V[j] = iv[base + j];
        // Convolution using your existing operator*.
        vi C = U * V;
        // delta = product(base, base+1, ..., base+d).
        ll delta = 1;
        FER(j, 0, d + 1)
        delta = mul(delta, base + j, bgs_mod);
        FER(k, 0, d + 1) {
            ll val = (k + d < sz(C) ? C[k + d] : 0);
            E.pb(mul(val, delta, bgs_mod));
            if (k < d) {
                delta = mul(delta, base + d + k + 1, bgs_mod);
                delta = mul(delta, iv[base + k], bgs_mod);
            }
        }
    }
    return E;
}

// Build once with prime bgs_mod. Queries require 0 <= n <= max_n or n >= mod.
struct FactorialBGS {
    ll mod = bgs_mod, d = 1;
    vi pref = {1};

    explicit FactorialBGS(ll max_n) {
        if (max_n < 64) {
            FER(i, 1, max_n + 1) pref.pb(mul(pref.back(), i, mod));
            return;
        }
        vi P = {1, 2};
        while (d <= max_n / (4 * d)) {
            vi E = extend4(P);
            vi Q(2 * d + 1);
            FER(m, 0, 2 * d + 1) Q[m] = mul(E[2 * m], E[2 * m + 1], mod);
            P.swap(Q);
            d <<= 1;
        }
        vi E = extend4(P);
        // pref[i] = (i * d)! modulo mod.
        pref.resize(max_n / d + 1);
        FER(i, 1, sz(pref)) pref[i] = mul(pref[i - 1], E[i - 1], mod);
    }

    ll query(ll n) const {
        if (n >= mod) return 0;
        ll blocks = n / d, ans = pref[blocks];
        for (ll x = blocks * d + 1; x <= n; ++x) ans = mul(ans, x, mod);
        return ans;
    }
};

inline ll factorial_bgs(ll n) {
    if (n >= bgs_mod) return 0;
    return FactorialBGS(n).query(n);
}
