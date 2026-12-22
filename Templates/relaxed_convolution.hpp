#pragma once
#include "ntt_poly.hpp"

// push devuelve [x^t] a*b al recibir a[t], b[t]. O(n log^2 n).
template <class T = Mint>
struct RelaxedConvolution {
    vector<T> a, b, c;

    T push(T x, T y) {
        a.push_back(x), b.push_back(y);
        int n = int(size(a));
        c.resize(2 * n);
        c[n - 1] += x * b[0];
        if (n > 1) c[n - 1] += y * a[0];
        // Cada par i,j > 0 pertenece al bloque de la mayor potencia de dos <= min(i,j).
        for (int k = 1; k < n and n % k == 0; k *= 2) {
            auto add = [&](int l, int r) {
                if (k <= 16) {
                    for (int i = 0; i < k; ++i)
                        for (int j = 0; j < k; ++j) c[n + i + j] += a[l + i] * b[r + j];
                    return;
                }
                vector<T> u(a.begin() + l, a.begin() + l + k), v(b.begin() + r, b.begin() + r + k);
                auto w = u * v;
                for (int i = 0; i < 2 * k - 1; ++i) c[n + i] += w[i];
            };
            add(k, n - k);
            if (n != 2 * k) add(n - k, k);
        }
        return c[n - 1];
    }
};

// b fijo, a llega online. Cada cruce de mitades se procesa una sola vez.
template <class T = Mint>
struct SemiRelaxed {
    vector<T> a, b, c;
    SemiRelaxed(vector<T> b) : b(move(b)) {}

    T push(T x) {
        a.push_back(x);
        int n = int(size(a)), k = n & -n, m = min(2 * k, int(size(b)));
        if (int(size(c)) < n + k) c.resize(n + k);
        if (m <= 32) {
            for (int j = 1; j < m; ++j)
                for (int i = max(n - k, n - j); i < min(n, n + k - j); ++i) c[i + j] += a[i] * b[j];
        } else {
            vector<T> u(a.end() - k, a.end()), v(b.begin(), b.begin() + m);
            auto w = u * v;
            for (int i = k; i < min(2 * k, int(size(w))); ++i) c[n - k + i] += w[i];
        }
        return c[n - 1] + (m ? x * b[0] : T(0));
    }
};

// f[i] = inicial[i] + sum_{j<i} f[j] * g[i-j].
template <class T>
vector<T> cdq_convolution(vector<T> f, const vector<T> &g) {
    auto solve = [&](auto &self, int l, int r) -> void {
        int m = min(r - l, int(size(g)));
        if (m <= 32) {
            for (int i = l; i < r; ++i)
                for (int j = 1; j < min(m, r - i); ++j) f[i + j] += f[i] * g[j];
            return;
        }
        int mid = (l + r) / 2;
        self(self, l, mid);
        vector<T> a(f.begin() + l, f.begin() + mid), b(g.begin(), g.begin() + m);
        auto c = a * b;
        for (int i = mid; i < min(r, l + int(size(c))); ++i) f[i] += c[i - l];
        self(self, mid, r);
    };
    solve(solve, 0, int(size(f)));
    return f;
}
