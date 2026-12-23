#pragma once
#include "matrix_base.hpp"

#ifndef FER
#define FER(i, a, b) for (int i = (a); i < (b); ++i)
#define MAT_LOCAL_FER
#endif

#ifndef sz
#define sz(x) int((x).size())
#define MAT_LOCAL_SZ
#endif

namespace mat {
// Módulo 2: cada palabra guarda 64 columnas. La salida empieza en ceros.
// Tanto los enteros como los caracteres '0' y '1' se leen por su bit bajo.
template <class Rows>
inline void binary_product(const Rows &a, const Rows &b, Rows &c, int n, int m, int k) {
    int words = k / 64 + (k % 64 != 0);
    vector<u64> ans(i64(n) * words), table(256LL * words);
    for (int l = 0; l < m; l += 8) {
        int len = min(8, m - l);
        // Precalcular los XOR posibles de estas ocho filas de B.
        FER(t, 0, len) {
            int bit = 1 << t;
            u64 *row = table.data() + i64(bit) * words;
            fill_n(row, words, 0);
            FER(j, 0, k) row[j / 64] |= u64(b[l + t][j] & 1) << (j % 64);
            FER(mask, 1, bit) {
                u64 *prev = table.data() + mask * i64(words);
                u64 *next = row + mask * i64(words);
                FER(j, 0, words) next[j] = prev[j] ^ row[j];
            }
        }
        // Los ocho bits de A eligen una combinación de filas de B.
        FER(i, 0, n) {
            int mask = 0;
            FER(t, 0, len) mask |= (a[i][l + t] & 1) << t;
            u64 *row = table.data() + i64(mask) * words;
            u64 *out = ans.data() + i64(i) * words;
            FER(j, 0, words) out[j] ^= row[j];
        }
    }
    FER(i, 0, n) FER(j, 0, k) {
        c[i][j] ^= (ans[i * i64(words) + j / 64] >> (j % 64)) & 1;
    }
}

inline vector<string> mul_mod2(const vector<string> &a, const vector<string> &b) {
    int n = sz(a), m = sz(b), k = m ? sz(b[0]) : 0;
    for (const auto &row : a)
        if (sz(row) != m) throw invalid_argument("mat::mul_mod2");
    for (const auto &row : b)
        if (sz(row) != k) throw invalid_argument("mat::mul_mod2");
    vector<string> c(n, string(k, '0'));
    if (n and m and k) binary_product(a, b, c, n, m, k);
    return c;
}
}  // namespace mat

#ifdef MAT_LOCAL_SZ
#undef sz
#undef MAT_LOCAL_SZ
#endif

#ifdef MAT_LOCAL_FER
#undef FER
#undef MAT_LOCAL_FER
#endif
