#pragma once
#include "matrix_rows.hpp"

#ifndef FER
#define FER(i, a, b) for (int i = (a); i < (b); ++i)
#define MAT_LOCAL_FER
#endif

namespace mat {
// det(xI - A) en orden creciente, modulo primo. O(n^3) tiempo, O(n^2) memoria.
inline vector<i64> charpoly(Matrix a, i64 mod) {
    if (a.n != a.m or mod < 2) throw invalid_argument("mat::charpoly");
    normalize(a, mod);
    int n = a.n;

    // Hessenberg superior por semejanza: cada cambio de filas se deshace en columnas.
    FER(k, 1, n) {
        int p = k;
        while (p < n and !a[p][k - 1]) p++;
        if (p == n) continue;
        if (p != k) {
            swap_ranges(a[k], a[k] + n, a[p]);
            FER(i, 0, n) swap(a[i][k], a[i][p]);
        }
        i64 inv = inv_unit(a[k][k - 1], mod);
        FER(i, k + 1, n) {
            if (!a[i][k - 1]) continue;
            i64 q = (__int128)a[i][k - 1] * inv % mod;
            eliminate(a, i, k, k - 1, q, mod);
            FER(j, 0, n) a[j][k] = (a[j][k] + (__int128)q * a[j][i]) % mod;
        }
    }

    // f[i] es el polinomio del bloque principal de orden i.
    vector<vector<i64>> f(n + 1);
    f[0] = {1};
    FER(i, 0, n) {
        auto &cur = f[i + 1];
        cur.resize(i + 2);
        copy(f[i].begin(), f[i].end(), cur.begin() + 1);
        i64 prod = 1;
        for (int j = i; j >= 0; j--) {
            i64 q = (__int128)prod * a[j][i] % mod;
            if (q) {
                FER(k, 0, j + 1) cur[k] = (cur[k] + (__int128)(mod - q) * f[j][k]) % mod;
            }
            if (!j or !a[j][j - 1]) break;
            prod = (__int128)prod * a[j][j - 1] % mod;
        }
    }
    return move(f[n]);
}
}  // namespace mat

#ifdef MAT_LOCAL_FER
#undef FER
#undef MAT_LOCAL_FER
#endif
