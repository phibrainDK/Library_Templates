#pragma once
#include "matrix_base.hpp"

#ifndef FER
#define FER(i, a, b) for (int i = (a); i < (b); ++i)
#define MAT_LOCAL_FER
#endif

namespace mat {
// Inverso por Euclides extendido. Un pivote no nulo puede no ser unidad.
inline i64 inv_unit(i64 x, i64 mod) {
    i64 a = mod, b = x;
    __int128 u = 0, v = 1;
    while (b) {
        i64 q = a / b;
        a -= q * b;
        u -= q * v;
        swap(a, b);
        swap(u, v);
    }
    if (a != 1) throw domain_error("Pivote sin inverso modular");
    return u < 0 ? u + mod : u;
}

// Fila dst -= q * src. Las entradas están en [0, mod).
inline void eliminate(Matrix &a, int dst, int src, int col, i64 q, i64 mod) {
    if (!q) return;
    auto x = a[dst], y = a[src];
    if (mod <= INT_MAX) {
        FER(j, col, a.m) {
            i64 r = x[j] - q * y[j] % mod;
            x[j] = r < 0 ? r + mod : r;
        }
    } else {
        FER(j, col, a.m) {
            i64 r = x[j] - (__int128)q * y[j] % mod;
            x[j] = r < 0 ? r + mod : r;
        }
    }
}

inline void scale(Matrix &a, int i, int col, i64 mod) {
    i64 inv = inv_unit(a[i][col], mod);
    FER(j, col, a.m) a[i][j] = (__int128)a[i][j] * inv % mod;
}

inline Matrix augment(const Matrix &a) {
    if (a.n != a.m) throw invalid_argument("Se requiere una matriz cuadrada");
    Matrix b(a.n, 2 * a.n);
    FER(i, 0, a.n) {
        copy_n(a[i], a.n, b[i]);
        b[i][i + a.n] = 1;
    }
    return b;
}

inline Matrix right_half(const Matrix &a) {
    Matrix b(a.n, a.n);
    FER(i, 0, a.n) copy_n(a[i] + a.n, a.n, b[i]);
    return b;
}
}  // namespace mat

#ifdef MAT_LOCAL_FER
#undef FER
#undef MAT_LOCAL_FER
#endif
