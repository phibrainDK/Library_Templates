#pragma once
#include <bits/stdc++.h>
using namespace std;

// N = 2^k. En XOR los enteros necesitan espacio para la division final.
template <class T>
void fwht(vector<T> &a, bool inv = false) {
    int n = int(size(a));
    assert(n and !(n & (n - 1)));
    for (int h = 1; h < n; h <<= 1)
        for (int i = 0; i < n; i += h * 2)
            for (int j = i; j < i + h; ++j) {
                T x = a[j], y = a[j + h];
                a[j] = x + y;
                a[j + h] = x - y;
            }
    if (inv) {
        if constexpr (is_integral_v<T> or is_same_v<T, unsigned __int128> or is_same_v<T, __int128>) {
            for (auto &x : a) x /= n;
        } else {
            T inv_n = T(1) / T(n);
            assert(inv_n * T(n) == T(1));
            for (auto &x : a) x *= inv_n;
        }
    }
}

// super = false suma submascaras (OR), true suma supermascaras (AND).
// inv aplica Mobius en el mismo orden.
template <class T>
void zeta(vector<T> &a, bool inv = false, bool super = false) {
    int n = int(size(a));
    assert(n and !(n & (n - 1)));
    for (int h = 1; h < n; h <<= 1)
        for (int i = 0; i < n; i += h * 2)
            for (int j = i; j < i + h; ++j) {
                auto &x = a[super ? j : j + h], &y = a[super ? j + h : j];
                if (inv) x -= y;
                else x += y;
            }
}

template <class T>
vector<T> xor_convolution(vector<T> a, vector<T> b) {
    int n = int(size(a));
    assert(n == int(size(b)));
    if (!n) return {};
    // Mod 2^64: retener log2(n) bits extra antes de dividir.
    if constexpr (is_unsigned_v<T> and sizeof(T) <= 8) {
        vector<unsigned __int128> u(a.begin(), a.end()), v(b.begin(), b.end());
        auto c = xor_convolution(move(u), move(v));
        return {c.begin(), c.end()};
    }
    fwht(a), fwht(b);
    for (int i = 0; i < n; ++i) a[i] *= b[i];
    fwht(a, true);
    return a;
}

template <class T>
vector<T> or_convolution(vector<T> a, vector<T> b, bool super = false) {
    int n = int(size(a));
    assert(n == int(size(b)));
    if (!n) return {};
    zeta(a, false, super), zeta(b, false, super);
    for (int i = 0; i < n; ++i) a[i] *= b[i];
    zeta(a, true, super);
    return a;
}

template <class T>
vector<T> and_convolution(vector<T> a, vector<T> b) {
    return or_convolution(move(a), move(b), true);
}
