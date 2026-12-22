#pragma once
namespace SMANK {
struct T {
    int d = 0, c = 0;
    inline void right(const int *b, const int *cc, int m, int row) {
        if (b[c] < m ? cc[c] >= row : cc[c] < row) ++d;
        ++c;
    }
    inline void up(const int *a, const int *cr, int m, int row) {
        if (a[row] < m ? cr[row] >= c : cr[row] < c) --d;
    }
};
inline void dfs(int n, int *s, const int *a, const int *b) {
    if (n == 1) {
        s[0] = 0;
        return;
    }
    int *row_match = s, *col_match = s + n;
    int half = n / 2, other = n - half;
    int *a_low = s + 2 * n, *a_low_pos = a_low + half;
    int *a_high = a_low_pos + half, *a_high_pos = a_high + other;
    int *b_low = a_high_pos + other, *b_low_pos = b_low + half;
    int *b_high = b_low_pos + half, *b_high_pos = b_high + other;
    int low_a_count = 0, high_a_count = 0, low_b_count = 0, high_b_count = 0;
    for (int i = 0; i < n; ++i) {
        int x = a[i], y = b[i];
        if (x < half) {
            a_low[low_a_count] = x;
            a_low_pos[low_a_count++] = i;
        } else {
            a_high[high_a_count] = x - half;
            a_high_pos[high_a_count++] = i;
        }
        if (y < half) {
            b_low[low_b_count] = y;
            b_low_pos[low_b_count++] = i;
        } else {
            b_high[high_b_count] = y - half;
            b_high_pos[high_b_count++] = i;
        }
    }
    int *sub_match = s + 6 * n;
    dfs(half, sub_match, a_low, b_low);
    for (int i = 0; i < half; ++i) {
        int row = a_low_pos[i];
        int col = b_low_pos[sub_match[i]];
        row_match[row] = col;
        col_match[col] = row;
    }
    dfs(other, sub_match, a_high, b_high);
    for (int i = 0; i < other; ++i) {
        int row = a_high_pos[i];
        int col = b_high_pos[sub_match[i]];
        row_match[row] = col;
        col_match[col] = row;
    }
    T neg, pos;
    int current_row = n;
    while (current_row) {
        while (pos.c != n) {
            T candidate = pos;
            candidate.right(b, col_match, half, current_row);
            if (candidate.d) break;
            pos = candidate;
        }
        --current_row;
        neg.up(a, row_match, half, current_row);
        pos.up(a, row_match, half, current_row);
        while (neg.d) neg.right(b, col_match, half, current_row);
        if (neg.c > pos.c) row_match[current_row] = pos.c;
    }
}

inline vector<int> multiply(const vector<int> &a, const vector<int> &b) {
    int n = a.size();
    if (!n) return {};
    int cap = 1;
    for (int m = n; m > 1; m = (m + 1) / 2) cap += 6 * m;
    vector<int> s(cap + n);
    int *vec = s.data() + cap;
    for (int i = 0; i < n; ++i) vec[b[i]] = i;
    dfs(n, s.data(), a.data(), vec);
    s.resize(n);
    return s;
}
}  // namespace SMANK
