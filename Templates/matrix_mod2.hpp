#pragma once
#include "matrix_binary.hpp"

#ifndef FER
#define FER(i, a, b) for (int i = (a); i < (b); ++i)
#define MAT_LOCAL_FER
#endif

#ifndef sz
#define sz(x) int((x).size())
#define MAT_LOCAL_SZ
#endif

namespace mat {
// En F2 restar filas es hacer XOR de palabras de 64 bits.
struct BinaryGauss {
    int n, m, words;
    vector<vector<u64>> rows;
    vector<int> pivots;

    BinaryGauss(const vector<string> &a, bool augment = false, optional<string_view> rhs = nullopt) {
        n = sz(a);
        m = n ? sz(a[0]) : 0;
        if (augment and n != m) throw invalid_argument("mat::inverse_mod2");
        if (rhs and (augment or sz(rhs.value()) != n)) throw invalid_argument("mat::solve_mod2");
        for (const auto &row : a)
            if (sz(row) != m) throw invalid_argument("mat::BinaryGauss");

        // En matrices altas trabajamos con la traspuesta para calcular rango.
        bool flip = !rhs and n > m;
        if (flip) swap(n, m);
        words = (m + (augment ? n : int(rhs.has_value())) + 63) / 64;
        rows.assign(n, vector<u64>(words));
        FER(i, 0, n) {
            FER(j, 0, m) {
                char bit = flip ? a[j][i] : a[i][j];
                if (bit == '1') rows[i][j / 64] |= 1ULL << (j % 64);
            }
            if (augment) rows[i][(m + i) / 64] |= 1ULL << ((m + i) % 64);
            if (rhs and (*rhs)[i] == '1') rows[i][m / 64] |= 1ULL << (m % 64);
        }
    }

    int reduce(bool full) {
        pivots.clear();
        int r = 0;
        FER(j, 0, m) {
            if (r == n) break;
            u64 bit = 1ULL << (j % 64);
            int p = r;
            while (p < n and !(rows[p][j / 64] & bit)) p++;
            if (p == n) continue;
            swap(rows[r], rows[p]);
            if (full) pivots.push_back(j);
            FER(i, full ? 0 : r + 1, n) {
                if (i == r or !(rows[i][j / 64] & bit)) continue;
                FER(k, j / 64, words) rows[i][k] ^= rows[r][k];
            }
            r++;
        }
        return r;
    }
};

struct BinarySolution {
    bool ok = false;
    string x;
    vector<string> basis;
};

// A y b usan caracteres '0' y '1'. Toda solucion es x XOR un subconjunto de basis.
inline BinarySolution solve_mod2(const vector<string> &a, string_view b) {
    BinaryGauss g(a, false, b);
    int r = g.reduce(true), m = g.m;
    auto bit = [&](int i, int j) { return (g.rows[i][j / 64] >> (j % 64)) & 1; };
    FER(i, r, g.n) if (bit(i, m)) return {};

    BinarySolution sol{true, string(m, '0'), {}};
    vector<bool> used(m);
    FER(i, 0, r) {
        used[g.pivots[i]] = true;
        sol.x[g.pivots[i]] += bit(i, m);
    }
    sol.basis.reserve(m - r);
    FER(j, 0, m) {
        if (used[j]) continue;
        sol.basis.emplace_back(m, '0');
        auto &v = sol.basis.back();
        v[j] = '1';
        FER(i, 0, r) v[g.pivots[i]] += bit(i, j);
    }
    return sol;
}

inline vector<string> kernel_mod2(const vector<string> &a) {
    return solve_mod2(a, string(sz(a), '0')).basis;
}

inline int rank_mod2(const vector<string> &a) {
    return BinaryGauss(a).reduce(false);
}

inline int det_mod2(const vector<string> &a) {
    if (!a.empty() and sz(a) != sz(a[0])) throw invalid_argument("mat::det_mod2");
    return rank_mod2(a) == sz(a);
}

inline optional<vector<string>> inverse_mod2(const vector<string> &a) {
    BinaryGauss b(a, true);
    int n = b.n;
    if (b.reduce(true) != n) return nullopt;
    vector<string> inv(n, string(n, '0'));
    FER(i, 0, n) FER(j, 0, n) {
        inv[i][j] += (b.rows[i][(n + j) / 64] >> ((n + j) % 64)) & 1;
    }
    return inv;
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
