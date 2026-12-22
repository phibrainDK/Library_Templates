#pragma once
#include <bits/stdc++.h>
using namespace std;

// Indices 1..n. El indice 0 queda reservado.
struct Dirichlet {
    int n;
    vector<int> primes;

    Dirichlet(int n) : n(n) {
        vector<bool> done(n + 1);
        for (int i = 2; i <= n; ++i) if (!done[i]) {
            primes.push_back(i);
            if (i <= n / i)
                for (int j = i * i; j <= n; j += i) done[j] = true;
        }
    }

    // Por defecto suma divisores. multiples cambia a suma de multiplos.
    template <class T>
    void zeta(vector<T> &a, bool inv = false, bool multiples = false) const {
        assert(int(size(a)) == n + 1);
        for (auto p : primes) {
            int m = n / p;
            if (multiples) {
                if (inv) for (int i = 1; i <= m; ++i) a[i] -= a[i * p];
                else for (int i = m; i; --i) a[i] += a[i * p];
            } else {
                if (inv) for (int i = m; i; --i) a[i * p] -= a[i];
                else for (int i = 1; i <= m; ++i) a[i * p] += a[i];
            }
        }
    }

    template <class T>
    vector<T> lcm_convolution(vector<T> a, vector<T> b, bool multiples = false) const {
        zeta(a, false, multiples), zeta(b, false, multiples);
        a[0] = 0;
        for (int i = 1; i <= n; ++i) a[i] *= b[i];
        zeta(a, true, multiples);
        return a;
    }

    template <class T>
    vector<T> gcd_convolution(vector<T> a, vector<T> b) const {
        return lcm_convolution(move(a), move(b), true);
    }

    template <class T>
    vector<T> multiply(const vector<T> &a, const vector<T> &b) const {
        vector<T> c(n + 1);
        for (int i = 1; i <= n; ++i)
            for (int j = 1; j <= n / i; ++j) c[i * j] += a[i] * b[j];
        return c;
    }

    template <class T>
    vector<T> inverse(const vector<T> &a) const {
        assert(n > 0 and a[1] != T(0));
        T inv = T(1) / a[1];
        assert(a[1] * inv == T(1));
        vector<T> b(n + 1);
        b[1] = 1;
        for (int i = 1; i <= n; ++i) {
            b[i] *= inv;
            for (int j = 2; j <= n / i; ++j) b[i * j] -= b[i] * a[j];
        }
        return b;
    }
};
