// Suffix Array (SA-IS) + LCP (Kasai) + RMQ para LCP.
#pragma once
#include <bits/stdc++.h>
using namespace std;

struct RMQ {
    static constexpr int B = 30;
    static constexpr uint32_t FULL_MASK = (1u << B) - 1;

    const vector<int> *values = nullptr;
    int n = 0, blocks = 0;
    vector<uint32_t> mask;
    vector<int> table;

    inline int op(int left, int right) const {
        return (*values)[left] < (*values)[right] ? left : right;
    }
    inline int msb(uint32_t value) const { return 31 - __builtin_clz(value); }
    inline int small(int right, int length = B) const {
        uint32_t window = mask[right] & ((1u << length) - 1);
        return right - msb(window);
    }

    inline void build(const vector<int> &input) {
        values = &input;
        n = (int)input.size();
        mask.assign(n, 0);
        if (!n) {
            blocks = 0;
            table.clear();
            return;
        }
        uint32_t current_mask = 0;
        for (int i = 0; i < n; ++i) {
            current_mask = (current_mask << 1) & FULL_MASK;
            while (current_mask && op(i, i - msb(current_mask & -current_mask)) == i)
                current_mask &= current_mask - 1;
            mask[i] = current_mask |= 1;
        }
        blocks = n / B;
        if (!blocks) {
            table.clear();
            return;
        }
        int levels = 1;
        while ((1 << levels) <= blocks) ++levels;
        table.assign(blocks * levels, 0);
        for (int i = 0; i < blocks; ++i) table[i] = small(B * i + B - 1);
        for (int level = 1; (1 << level) <= blocks; ++level) {
            int length = 1 << level, half = length >> 1;
            for (int i = 0; i + length <= blocks; ++i) {
                table[blocks * level + i] = op(table[blocks * (level - 1) + i],
                                               table[blocks * (level - 1) + i + half]);
            }
        }
    }

    // indice del minimo en [l, r]
    inline int query_index(int left, int right) const {
        int length = right - left + 1;
        if (length <= B) return small(right, length);
        int answer = op(small(left + B - 1), small(right));
        int first_block = left / B + 1, last_block = right / B - 1;
        if (first_block <= last_block) {
            int level = msb(last_block - first_block + 1);
            answer = op(answer, op(table[blocks * level + first_block],
                                   table[blocks * level + last_block - (1 << level) + 1]));
        }
        return answer;
    }
};

struct SA {
    string s;
    int n;
    vector<int> sa, rk, lcp;
    RMQ rmq;

    static vector<int> sa_is(const vector<int> &values, int upper) {
        int length = (int)values.size();
        if (!length) return {};
        if (length == 1) return {0};
        if (length == 2) return values[0] < values[1] ? vector<int>{0, 1} : vector<int>{1, 0};
        vector<int> result(length, -1), sum_l(upper + 2), sum_s(upper + 2), lms_map(length + 1, -1);
        vector<unsigned char> is_s(length);
        for (int i = length - 2; i >= 0; --i)
            is_s[i] = values[i] == values[i + 1] ? is_s[i + 1] : values[i] < values[i + 1];
        for (int i = 0; i < length; ++i) {
            if (is_s[i]) ++sum_l[values[i] + 1];
            else ++sum_s[values[i]];
        }
        for (int i = 0; i <= upper; ++i) {
            sum_s[i] += sum_l[i];
            sum_l[i + 1] += sum_s[i];
        }
        auto induce = [&](const vector<int> &lms) {
            fill(result.begin(), result.end(), -1);
            vector<int> buffer(sum_s);
            for (int position : lms) result[buffer[values[position]]++] = position;
            buffer = sum_l;
            result[buffer[values[length - 1]]++] = length - 1;
            for (int i = 0; i < length; ++i) {
                int position = result[i];
                if (position > 0 && !is_s[position - 1])
                    result[buffer[values[position - 1]]++] = position - 1;
            }
            buffer = sum_l;
            for (int i = length - 1; i >= 0; --i) {
                int position = result[i];
                if (position > 0 && is_s[position - 1])
                    result[--buffer[values[position - 1] + 1]] = position - 1;
            }
        };
        int lms_count = 0;
        for (int i = 1; i < length; ++i)
            if (!is_s[i - 1] && is_s[i]) lms_map[i] = lms_count++;
        vector<int> lms;
        lms.reserve(lms_count);
        for (int i = 1; i < length; ++i)
            if (!is_s[i - 1] && is_s[i]) lms.push_back(i);
        induce(lms);
        if (lms_count) {
            vector<int> sorted_lms;
            sorted_lms.reserve(lms_count);
            for (int position : result)
                if (position >= 0 && lms_map[position] != -1) sorted_lms.push_back(position);
            vector<int> reduced(lms_count);
            int reduced_upper = 0;
            reduced[lms_map[sorted_lms[0]]] = 0;
            for (int i = 1; i < lms_count; ++i) {
                int left = sorted_lms[i - 1], right = sorted_lms[i];
                int left_end = lms_map[left] + 1 < lms_count ? lms[lms_map[left] + 1] : length;
                int right_end = lms_map[right] + 1 < lms_count ? lms[lms_map[right] + 1] : length;
                bool same = left_end - left == right_end - right;
                while (same && left < left_end) {
                    if (values[left++] != values[right++]) same = false;
                }
                if (!same) ++reduced_upper;
                reduced[lms_map[sorted_lms[i]]] = reduced_upper;
            }
            vector<int> reduced_sa = sa_is(reduced, reduced_upper);
            for (int i = 0; i < lms_count; ++i) sorted_lms[i] = lms[reduced_sa[i]];
            induce(sorted_lms);
        }
        return result;
    }

    inline void build_sa() {
        n = (int)s.size();
        vector<int> values(n);
        for (int i = 0; i < n; ++i) values[i] = (unsigned char)s[i];
        sa = sa_is(values, 255);
        rk.assign(n, 0);
        for (int i = 0; i < n; ++i) rk[sa[i]] = i;
    }

    inline void build_lcp() {
        lcp.assign(max(0, n - 1), 0);
        int k = 0;
        for (int i = 0; i < n; ++i) {
            int pos = rk[i];
            if (pos == n - 1) {
                k = 0;
                continue;
            }
            int j = sa[pos + 1];
            while (i + k < n && j + k < n && s[i + k] == s[j + k]) ++k;
            lcp[pos] = k;
            if (k) --k;
        }
    }

    inline void build_rmq() { rmq.build(lcp); }

    inline void build() {
        build_sa();
        build_lcp();
        build_rmq();
    }

    // LCP de los sufijos que empiezan en posiciones i y j.
    inline int get_lcp_pos(int i, int j) const {
        if (i == j) return n - i;
        int a = rk[i], b = rk[j];
        if (a > b) swap(a, b);
        return lcp[rmq.query_index(a, b - 1)];
    }

    // LCP entre los sufijos sa[a] y sa[b].
    inline int get_lcp_rank(int a, int b) const {
        if (a == b) return n - sa[a];
        if (a > b) swap(a, b);
        return lcp[rmq.query_index(a, b - 1)];
    }

    inline int best_neighbor_lcp(int pos) const {
        int ans = 0;
        if (pos > 0) ans = max(ans, lcp[pos - 1]);
        if (pos + 1 < n) ans = max(ans, lcp[pos]);
        return ans;
    }
};
