#pragma once
#include "matrix_rows.hpp"

#ifndef FER
#define FER(i, a, b) for (int i = (a); i < (b); ++i)
#define MAT_LOCAL_FER
#endif

#ifndef sz
#define sz(x) int((x).size())
#define MAT_LOCAL_SZ
#endif

#ifndef pb
#define pb push_back
#define MAT_LOCAL_PB
#endif

namespace mat {
// Campo primo. Solo las primeras cols columnas pueden aportar pivotes.
struct Reduction {
    vector<int> pivots;
    i64 det = 1;
};

inline Reduction gauss(Matrix &a, int cols, i64 mod, bool reduced) {
    if (mod < 2 or cols < 0 or cols > a.m) throw invalid_argument("mat::gauss");
    normalize(a, mod);
    Reduction res;
    int r = 0;
    FER(j, 0, cols) {
        if (r == a.n) break;
        int p = r;
        while (p < a.n and !a[p][j]) p++;
        if (p == a.n) continue;
        if (p != r) {
            swap_ranges(a[r] + j, a[r] + a.m, a[p] + j);
            res.det = mod - res.det;
        }
        res.det = (__int128)res.det * a[r][j] % mod;
        res.pivots.pb(j);
        scale(a, r, j, mod);
        FER(i, reduced ? 0 : r + 1, a.n) {
            if (i != r) eliminate(a, i, r, j, a[i][j], mod);
        }
        r++;
    }
    if (r < cols) res.det = 0;
    return res;
}

inline i64 det(Matrix a, i64 mod) {
    if (a.n != a.m) throw invalid_argument("mat::det");
    return gauss(a, a.m, mod, false).det;
}

inline int rank(Matrix a, i64 mod) {
    auto res = gauss(a, a.m, mod, false);
    return sz(res.pivots);
}

inline optional<Matrix> inverse(const Matrix &a, i64 mod) {
    Matrix b = augment(a);
    if (!gauss(b, a.n, mod, true).det) return nullopt;
    return right_half(b);
}

struct Solution {
    bool ok = false;
    vector<i64> x;
    vector<vector<i64>> basis;
};

// Todas las soluciones son x + una combinación lineal de basis.
template <class T>
inline Solution solve(const Matrix &a, const vector<T> &b, i64 mod) {
    if (sz(b) != a.n) throw invalid_argument("mat::solve");
    Matrix aug(a.n, a.m + 1);
    FER(i, 0, a.n) {
        if (a.m) copy_n(a[i], a.m, aug[i]);
        aug[i][a.m] = b[i];
    }
    auto piv = gauss(aug, a.m, mod, true).pivots;
    FER(i, sz(piv), a.n) if (aug[i][a.m]) return {};

    Solution sol{true, vector<i64>(a.m), {}};
    vector<bool> used(a.m);
    FER(i, 0, sz(piv)) {
        used[piv[i]] = true;
        sol.x[piv[i]] = aug[i][a.m];
    }
    FER(j, 0, a.m) {
        if (used[j]) continue;
        vector<i64> v(a.m);
        v[j] = 1;
        FER(i, 0, sz(piv)) if (aug[i][j]) v[piv[i]] = mod - aug[i][j];
        sol.basis.pb(move(v));
    }
    return sol;
}

inline vector<vector<i64>> kernel(const Matrix &a, i64 mod) {
    return solve(a, vector<i64>(a.n), mod).basis;
}
}  // namespace mat

#ifdef MAT_LOCAL_PB
#undef pb
#undef MAT_LOCAL_PB
#endif

#ifdef MAT_LOCAL_SZ
#undef sz
#undef MAT_LOCAL_SZ
#endif

#ifdef MAT_LOCAL_FER
#undef FER
#undef MAT_LOCAL_FER
#endif
