#pragma once
inline ll add(ll a, ll b, ll mod) { return a + b < mod ? a + b : a + b - mod; }
inline ll rem(ll a, ll b, ll mod) { return a >= b ? a - b : a - b + mod; }
inline ll mul(ll a, ll b, ll mod) { return (__int128)a * b % mod; }
inline void mul_step(ll &a, ll b, ll mod) { a = (__int128)a * b % mod; }
inline ll bp(ll a, ll p, ll mod) {
    ll ret = 1;
    for (; p; p >>= 1, mul_step(a, a, mod)) (p & 1) and (mul_step(ret, a, mod), 1);
    return ret;
}
