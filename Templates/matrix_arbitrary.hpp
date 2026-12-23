#pragma once
#include "matrix_rows.hpp"

#ifndef FER
#define FER(i, a, b) for (int i = (a); i < (b); ++i)
#define MAT_LOCAL_FER
#endif

namespace mat {
// Euclides por filas para módulos compuestos. Si el pivote es unidad,
// una sola división modular permite eliminar el resto de la columna.
inline i64 triangular(Matrix &a, i64 mod) {
    normalize(a, mod);
    i64 ans = 1 % mod;
    FER(j, 0, a.n) {
        int i = j + 1;
        while (i < a.n and gcd(a[j][j], mod) != 1) {
            while (a[i][j]) {
                i64 q = a[j][j] / a[i][j];
                eliminate(a, j, i, j, q, mod);
                swap_ranges(a[j] + j, a[j] + a.m, a[i] + j);
                if (ans) ans = mod - ans;
            }
            i++;
        }
        if (!a[j][j]) return 0;
        ans = (__int128)ans * a[j][j] % mod;
        if (!ans) return 0;
        if (i < a.n) {
            i64 inv = inv_unit(a[j][j], mod);
            FER(r, i, a.n) {
                i64 q = (__int128)a[r][j] * inv % mod;
                eliminate(a, r, j, j, q, mod);
            }
        }
    }
    return ans;
}

inline i64 det_any(Matrix a, i64 mod) {
    if (a.n != a.m) throw invalid_argument("mat::det_any");
    return triangular(a, mod);
}

inline optional<Matrix> inverse_any(const Matrix &a, i64 mod) {
    if (mod <= 0 or a.n != a.m) throw invalid_argument("mat::inverse_any");
    if (mod == 1) return Matrix(a.n, a.n);
    Matrix b = augment(a);
    if (gcd(triangular(b, mod), mod) != 1) return nullopt;
    for (int j = a.n - 1; j >= 0; j--) {
        scale(b, j, j, mod);
        FER(i, 0, j) eliminate(b, i, j, j, b[i][j], mod);
    }
    return right_half(b);
}
}  // namespace mat

#ifdef MAT_LOCAL_FER
#undef FER
#undef MAT_LOCAL_FER
#endif
