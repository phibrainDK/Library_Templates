#pragma once
#include "matrix_binary.hpp"

#ifndef FER
#define FER(i, a, b) for (int i = (a); i < (b); ++i)
#define MAT_LOCAL_FER
#endif

namespace mat {
inline void add(Block c, Block a, Block b, i64 mod) {
    FER(i, 0, c.n) FER(j, 0, c.m) {
        u64 x = u64(a[i][j]) + b[i][j];
        c[i][j] = x >= u64(mod) ? x - mod : x;
    }
}

inline void sub(Block c, Block a, Block b, i64 mod) {
    FER(i, 0, c.n) FER(j, 0, c.m) {
        i64 x = a[i][j] - b[i][j];
        c[i][j] = x < 0 ? x + mod : x;
    }
}

// Con residuos de 63 bits caben cuatro productos en 128 bits sin signo.
inline void blocked_large(Block a, Block b, Block c, i64 mod) {
    const int width = 32;
    FER(i, 0, a.n) {
        for (int j = 0; j < b.m; j += width) {
            int w = min(width, b.m - j);
            unsigned __int128 sum[width] = {};
            FER(k, 0, a.m) {
                FER(t, 0, w) sum[t] += (unsigned __int128)a[i][k] * b[k][j + t];
                if (k % 4 == 3) { FER(t, 0, w) sum[t] %= mod; }
            }
            FER(t, 0, w) c[i][j + t] = sum[t] % mod;
        }
    }
}

// GCC elige la versión AVX2 si la CPU la soporta.
#if defined(__GNUC__) and !defined(__clang__) and defined(__x86_64__) and !defined(MAT_PORTABLE)
__attribute__((target_clones("avx2", "default"), optimize("O3")))
#elif defined(__GNUC__) and !defined(__clang__)
__attribute__((optimize("O3")))
#endif
inline void blocked(Block a, Block b, Block c, i64 mod) {
    if (mod > INT_MAX) return blocked_large(a, b, c, mod);

    // Para mod <= INT_MAX cada producto ocupa como máximo 62 bits.
    // Cada suma empieza con los 32 bits bajos de la tanda anterior.
    int batch = min<u64>(a.m, (ULLONG_MAX - UINT_MAX) / (mod - 1) / (mod - 1));
    const int width = 64, rows = 4;
    for (int j = 0; j < b.m; j += width)
        for (int i = 0; i < a.n; i += rows) {
            int h = min(rows, a.n - i), w = min(width, b.m - j);
            u64 low[rows][width] = {}, high[rows][width] = {};
            for (int k = 0; k < a.m;) {
                int end = k + min(batch, a.m - k);
                for (; k < end; k++) {
                    FER(r, 0, h) {
                        unsigned x = a[i + r][k];
                        FER(t, 0, w) low[r][t] += u64(x) * unsigned(b[k][j + t]);
                    }
                }
                // La suma exacta es high * 2^32 + low. Solo dividimos al final.
                if (k < a.m) {
                    FER(r, 0, h) FER(t, 0, w) {
                        high[r][t] += low[r][t] >> 32;
                        low[r][t] &= UINT_MAX;
                    }
                }
            }
            FER(r, 0, h) FER(t, 0, w) {
                __int128 sum = (__int128)high[r][t] << 32;
                c[i + r][j + t] = (sum + low[r][t]) % mod;
            }
        }
}

// Strassen-Winograd: 7 productos y 15 sumas o restas por nivel.
inline void winograd(Block a, Block b, Block c, i64 mod, int depth) {
    if (!depth) return blocked(a, b, c, mod);

    auto a11 = a.part(0, 0), a12 = a.part(0, 1), a21 = a.part(1, 0), a22 = a.part(1, 1);
    auto b11 = b.part(0, 0), b12 = b.part(0, 1), b21 = b.part(1, 0), b22 = b.part(1, 1);
    auto c11 = c.part(0, 0), c12 = c.part(0, 1), c21 = c.part(1, 0), c22 = c.part(1, 1);

    int n = a11.n, m = a11.m, k = b11.m;
    Matrix s(n, m), t(m, k);
    Matrix p1(n, k), p2(n, k), p3(n, k), p4(n, k), p5(n, k), p6(n, k), p7(n, k);
    auto product = [&](Block out, Block x, Block y) {
        winograd(x, y, out, mod, depth - 1);
    };

    product(p1, a11, b11);
    product(p2, a12, b21);

    // S1 = A21 + A22, T1 = B12 - B11
    add(s, a21, a22, mod);
    sub(t, b12, b11, mod);
    product(p5, s, t);

    // S2 = S1 - A11, T2 = B22 - T1
    sub(s, s, a11, mod);
    sub(t, b22, t, mod);
    product(p6, s, t);

    // P3 = (A12 - S2) B22, P4 = A22 (T2 - B21)
    sub(s, a12, s, mod);
    sub(t, t, b21, mod);
    product(p3, s, b22);
    product(p4, a22, t);

    // P7 = (A11 - A21) (B22 - B12)
    sub(s, a11, a21, mod);
    sub(t, b22, b12, mod);
    product(p7, s, t);

    // U = P1 + P6, V = U + P7, W = U + P5
    add(c11, p1, p2, mod);
    add(c12, p1, p6, mod);
    add(c21, c12, p7, mod);
    add(c12, c12, p5, mod);
    add(c22, c21, p5, mod);
    sub(c21, c21, p4, mod);
    add(c12, c12, p3, mod);
}

inline Matrix mul(const Matrix &a, const Matrix &b, i64 mod, int depth = -1) {
    if (a.m != b.n or mod <= 0 or depth < -1 or depth > 10) throw invalid_argument("mat::mul");
    if (mod == 1 or !a.n or !a.m or !b.m) return Matrix(a.n, b.m);
    if (mod == 2) {
        Matrix c(a.n, b.m);
        binary_product(a, b, c, a.n, a.m, b.m);
        return c;
    }
    if (depth == -1) {
        depth = 0;
        int small = min({a.n, a.m, b.m});
        while ((small >> depth) >= 256) depth++;
    }
    // Solo se completa al siguiente múltiplo de 2^depth en cada eje.
    int step = 1 << depth;
    auto pad = [&](int n) {
        if (n > INT_MAX - (step - 1)) throw length_error("mat::mul");
        return (n + step - 1) / step * step;
    };
    auto prepare = [&](const Matrix &src) {
        Matrix dst(pad(src.n), pad(src.m));
        FER(i, 0, src.n) FER(j, 0, src.m) {
            i64 x = src[i][j] % mod;
            dst[i][j] = x < 0 ? x + mod : x;
        }
        return dst;
    };
    auto x = prepare(a), y = prepare(b);
    Matrix c(x.n, y.m);
    winograd(x, y, c, mod, depth);
    if (c.n == a.n and c.m == b.m) return c;
    Matrix ans(a.n, b.m);
    FER(i, 0, a.n) copy_n(c[i], b.m, ans[i]);
    return ans;
}

// A^0 = I. Cada producto usa la misma selección de algoritmo que mul.
inline Matrix power(Matrix a, i64 exp, i64 mod) {
    if (a.n != a.m or exp < 0 or mod <= 0) throw invalid_argument("mat::power");
    if (mod == 1) return Matrix(a.n, a.n);
    if (!exp) return identity(a.n);
    normalize(a, mod);
    Matrix ans = a;
    int bit = 63 - __builtin_clzll(exp);
    for (int i = bit - 1; i >= 0; i--) {
        ans = mul(ans, ans, mod);
        if ((exp >> i) & 1) ans = mul(ans, a, mod);
    }
    return ans;
}
}  // namespace mat

#ifdef MAT_LOCAL_FER
#undef FER
#undef MAT_LOCAL_FER
#endif
