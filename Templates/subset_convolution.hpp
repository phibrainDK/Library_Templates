#pragma once
#include "fwht.hpp"

template <class T>
vector<vector<T>> ranked_zeta(const vector<T> &a) {
    assert(!a.empty());
    int n = int(size(a)), k = __lg(n);
    vector<vector<T>> f(k + 1, vector<T>(n));
    for (int s = 0; s < n; ++s) f[__builtin_popcount(s)][s] = a[s];
    for (auto &v : f) zeta(v);
    return f;
}

template <class T>
void ranked_mobius(vector<vector<T>> &f) {
    for (auto &v : f) zeta(v, true);
}

template <class T>
vector<T> subset_convolution(const vector<T> &a, const vector<T> &b) {
    int n = int(size(a));
    assert(n == int(size(b)) and n and !(n & (n - 1)));
    vector<T> c(n);
    if (n <= 1024) {
        for (int s = 0; s < n; ++s) {
            c[s] = a[0] * b[s];
            for (int t = s; t; t = (t - 1) & s) c[s] += a[t] * b[s ^ t];
        }
        return c;
    }
    auto f = ranked_zeta(a), g = ranked_zeta(b);
    vector<T> v(n);
    for (int k = 0; k <= __lg(n); ++k) {
        fill(v.begin(), v.end(), T(0));
        for (int i = 0; i <= k; ++i)
            for (int s = 0; s < n; ++s) v[s] += f[i][s] * g[k - i][s];
        zeta(v, true);
        for (int s = 0; s < n; ++s)
            if (__builtin_popcount(s) == k) c[s] = v[s];
    }
    return c;
}

// Al agregar un bit x, x^2 = 0. exp(a+xb) = exp(a)(1+xb).
template <class T>
vector<T> set_exp(const vector<T> &a) {
    int n = int(size(a));
    assert(n and !(n & (n - 1)) and a[0] == T(0));
    vector<T> f{T(1)};
    f.reserve(n);
    for (int i = 1; i < n; i *= 2) {
        auto v = subset_convolution(f, vector<T>(a.begin() + i, a.begin() + 2 * i));
        f.insert(f.end(), v.begin(), v.end());
    }
    return f;
}

// log(a+xb) = log(a)+xb/a. Mantiene a^-1 en las mitades ya calculadas.
template <class T>
vector<T> set_inverse(const vector<T> &a, bool log = false) {
    int n = int(size(a));
    assert(n and !(n & (n - 1)) and a[0] != T(0));
    vector<T> f{T(1) / a[0]}, g(log ? n : 0);
    f.reserve(n);
    for (int i = 1; i < n; i *= 2) {
        auto v = subset_convolution(f, vector<T>(a.begin() + i, a.begin() + 2 * i));
        if (log) {
            copy(v.begin(), v.end(), g.begin() + i);
            if (2 * i == n) break;
        }
        auto w = subset_convolution(f, v);
        for (auto x : w) f.push_back(-x);
    }
    return log ? move(g) : move(f);
}

template <class T>
vector<T> set_log(const vector<T> &a) {
    assert(!a.empty() and a[0] == T(1));
    return set_inverse(a, true);
}
