#pragma once
#include <bits/stdc++.h>
using namespace std;

// C[k] = min/max de A[i] + B[j] con i+j = k. n = |A|, m = |B|.
// Op   A           B           Llamada                  Tiempo
// min  convexa     convexa     min_plus(a,b,true)       O(n+m)
// min  convexa     arbitraria  min_plus(a,b)            O(n+m)
// min  concava     arbitraria  min_plus_concave(a,b)    O(n+m log m)
// max  concava     concava     max_plus(a,b,true)       O(n+m)
// max  concava     arbitraria  max_plus(a,b)            O(n+m)
// max  convexa     arbitraria  max_plus_convex(a,b)     O(n+m log m)
// min  arbitraria  arbitraria  min_plus_naive(a,b)      O(nm)
// Si solo B tiene la forma pedida, intercambia a y b.
// Convexa: diferencias no decrecientes. Concava: no crecientes.

// better(i,j,k) indica si la columna j mejora a k en la fila i.
template <class F>
vector<int> smawk(int n, int m, F better) {
    assert(m > 0);
    vector<int> ans(n), cols(m);
    iota(cols.begin(), cols.end(), 0);
    auto solve = [&](auto &self, int d, const vector<int> &v) -> void {
        if (d > n) return;
        vector<int> w;
        w.reserve(min(n / d, int(size(v))));
        for (auto j : v) {
            while (!w.empty() and better(int(size(w)) * d - 1, j, w.back())) w.pop_back();
            if (int(size(w)) < n / d) w.push_back(j);
        }
        self(self, d * 2, w);
        int l = 0;
        for (int i = d - 1; i < n; i += d * 2) {
            int r = i + d < n ? ans[i + d] : w.back();
            ans[i] = w[l];
            while (w[l] != r) {
                ++l;
                if (better(i, w[l], ans[i])) ans[i] = w[l];
            }
        }
    };
    solve(solve, 1, cols);
    return ans;
}

// a convexa, b arbitraria. Si ambas son convexas basta mezclar pendientes.
template <class T>
vector<T> min_plus(const vector<T> &a, const vector<T> &b, bool both = false, bool mx = false) {
    int n = int(size(a)), m = int(size(b));
    if (!n or !m) return {};
    vector<T> c(n + m - 1);
    auto better = [mx](T x, T y) { return mx ? x > y : x < y; };
    if (both) {
        int i = 0, j = 0;
        c[0] = a[0] + b[0];
        while (i + j < n + m - 2) {
            if (j + 1 == m or (i + 1 < n and better(a[i + 1] + b[j], a[i] + b[j + 1]))) ++i;
            else ++j;
            c[i + j] = a[i] + b[j];
        }
    } else {
        auto pos = smawk(n + m - 1, m, [&](int i, int j, int k) {
            if (j > i) return false;
            if (i - k >= n) return true;
            return better(a[i - j] + b[j], a[i - k] + b[k]);
        });
        for (int i = 0; i < n + m - 1; ++i) c[i] = a[i - pos[i]] + b[pos[i]];
    }
    return c;
}

template <class T>
vector<T> max_plus(const vector<T> &a, const vector<T> &b, bool both = false) {
    return min_plus(a, b, both, true);
}

template <class T>
vector<T> min_plus_concave(const vector<T> &a, const vector<T> &b, bool mx = false) {
    int n = int(size(a)), m = int(size(b));
    if (!n or !m) return {};
    vector<T> c(n + m - 1, mx ? numeric_limits<T>::lowest() : numeric_limits<T>::max());
    auto better = [mx](T x, T y) { return mx ? x > y : x < y; };

    // Las columnas [l,r) coinciden en las filas [r-1,l+n).
    // Invertir las columnas de ese rectangulo permite usar SMAWK.
    auto solve = [&](auto &self, int l, int r, int lo, int hi) -> void {
        int x = max(lo, r - 1), y = min(hi, l + n);
        if (x < y) {
            auto cost = [&](int i, int t) {
                int j = r - 1 - t;
                return a[x + i - j] + b[j];
            };
            if (r - l <= 8 and y - x <= 8) {
                for (int i = 0; i < y - x; ++i)
                    for (int j = 0; j < r - l; ++j) {
                        T v = cost(i, j);
                        if (better(v, c[x + i])) c[x + i] = v;
                    }
            } else {
                auto pos = smawk(y - x, r - l, [&](int i, int j, int k) {
                    return better(cost(i, j), cost(i, k));
                });
                for (int i = 0; i < y - x; ++i) {
                    T v = cost(i, pos[i]);
                    if (better(v, c[x + i])) c[x + i] = v;
                }
            }
        }
        if (r - l == 1) return;
        int mid = (l + r) / 2;
        self(self, l, mid, 0, r - 1);
        self(self, mid, r, l + n, n + m - 1);
    };
    solve(solve, 0, m, 0, n + m - 1);
    return c;
}

template <class T>
vector<T> max_plus_convex(const vector<T> &a, const vector<T> &b) {
    return min_plus_concave(a, b, true);
}

template <class T>
vector<T> min_plus_naive(const vector<T> &a, const vector<T> &b) {
    if (a.empty() or b.empty()) return {};
    vector<T> c(size(a) + size(b) - 1, numeric_limits<T>::max());
    for (int i = 0; i < int(size(a)); ++i)
        for (int j = 0; j < int(size(b)); ++j) c[i + j] = min(c[i + j], a[i] + b[j]);
    return c;
}
