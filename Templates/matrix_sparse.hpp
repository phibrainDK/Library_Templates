#pragma once
#include "matrix_gauss.hpp"

#ifndef FER
#define FER(i, a, b) for (int i = (a); i < (b); ++i)
#define MAT_LOCAL_FER
#endif

#ifndef sz
#define sz(x) int((x).size())
#define MAT_LOCAL_SZ
#endif

namespace mat {
struct SparseEntry {
    int row, col;
    i64 value;
};

// Berlekamp-Massey. C representa x^L + C[1] x^(L-1) + ... + C[L].
inline vector<i64> sparse_recurrence(const vector<i64> &s, int n, i64 mod) {
    vector<i64> c(1, 1), b(1, 1);
    int l = 0, shift = 1;
    i64 inv = 1;
    FER(i, 0, 2 * n) {
        i64 d = s[i];
        FER(j, 1, l + 1) d = (d + (__int128)c[j] * s[i - j]) % mod;
        if (d) {
            i64 q = (__int128)d * inv % mod;
            vector<i64> prev;
            if (2 * l <= i) prev = c;
            int j = shift;
            if (2 * l <= i) c.resize(i + 2 - l);
            for (auto x : b) {
                c[j] = (c[j] + (__int128)(mod - q) * x) % mod;
                j++;
            }
            if (2 * l <= i) {
                b.swap(prev);
                l = i + 1 - l;
                inv = inv_unit(d, mod);
                shift = 0;
            }
        }
        shift++;
    }
    return c;
}

// Modulo primo, indices desde 0, entradas repetidas se suman.
// Wiedemann aleatorio O(n*(n+m)), memoria O(n+m). Para campos pequenos
// o tras cuatro proyecciones inconclusas usa Gauss O(n^3), memoria O(n^2).
inline i64 det_sparse(int n, vector<SparseEntry> a, i64 mod) {
    if (n < 0 or mod < 2) throw invalid_argument("mat::det_sparse");
    for (auto &[i, j, x] : a) {
        if (i < 0 or i >= n or j < 0 or j >= n) throw invalid_argument("mat::det_sparse");
        x %= mod;
        if (x < 0) x += mod;
    }
    if (!n) return 1;
    static thread_local mt19937_64 rng(chrono::steady_clock::now().time_since_epoch().count());
    uniform_int_distribution<i64> rand_diag(1, mod - 1), rand_vec(0, mod - 1);
    for (int trial = 0; trial < 4 and mod > 16LL * n * n; trial++) {
        vector<i64> u(n), v(n), w(n), diag(n), s(2 * n);
        i64 prod = 1;
        FER(i, 0, n) {
            u[i] = rand_vec(rng);
            v[i] = rand_vec(rng);
            diag[i] = rand_diag(rng);
            prod = (__int128)prod * diag[i] % mod;
        }
        // s[k] = u^T (D A)^k v
        FER(k, 0, 2 * n) {
            FER(i, 0, n) s[k] = (s[k] + (__int128)u[i] * v[i]) % mod;
            fill(w.begin(), w.end(), 0);
            for (auto [i, j, x] : a) w[i] = (w[i] + (__int128)x * v[j]) % mod;
            FER(i, 0, n) v[i] = (__int128)w[i] * diag[i] % mod;
        }
        auto c = sparse_recurrence(s, n, mod);
        // El polinomio minimo proyectado divide al caracteristico.
        if (!c.back()) return 0;
        if (sz(c) == n + 1) {
            i64 d = n & 1 ? mod - c.back() : c.back();
            return (__int128)d * inv_unit(prod, mod) % mod;
        }
    }
    Matrix dense(n, n);
    for (auto [i, j, x] : a) dense[i][j] = ((__int128)dense[i][j] + x) % mod;
    return det(move(dense), mod);
}
}

#ifdef MAT_LOCAL_FER
#undef FER
#undef MAT_LOCAL_FER
#endif
#ifdef MAT_LOCAL_SZ
#undef sz
#undef MAT_LOCAL_SZ
#endif
