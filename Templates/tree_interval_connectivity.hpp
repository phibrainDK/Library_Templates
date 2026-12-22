// Tree Interval Connectivity (a.k.a. "Splitter" / common intervals of a tree).
// Dado un arbol con vertices etiquetados 0..n-1, responde en O(1) si el
// subgrafo inducido por un intervalo de etiquetas [l, r] es conexo.
// Preprocesamiento O(n). Tecnica basada en:
//   - Belghiti, Habib  -- A General Method for Common Intervals (2013).
//   - Heber, Savage    -- Common Intervals of Trees (2005).
// Uso:
//   tree_interval::Splitter sp;
//   sp.build(adj);          // adj: vector<vector<int>> de n vertices
//   if (sp.ok(l, r)) ...    // 0 <= l <= r < n
#pragma once
#include <bits/stdc++.h>
using namespace std;

#ifndef pb
#define pb push_back
#endif
#ifndef sz
#define sz(x) int((x).size())
#endif
#ifndef all
#define all(v) (v).begin(), (v).end()
#endif
#ifndef FER
#define FER(i, a, b) for (int i = (int)(a); i < (int)(b); ++i)
#endif
#ifndef IFR
#define IFR(i, a, b) for (int i = (int)(a); i >= (int)(b); --i)
#endif

namespace tree_interval {

struct RMQ {
    static constexpr int B = 30;
    static constexpr uint32_t FULL_MASK = (1u << B) - 1;

    const vector<int> *values = nullptr;
    int n = 0, blocks = 0;
    vector<uint32_t> mask;
    vector<int> table;

    inline int op(int left, int right) const { return (*values)[left] < (*values)[right] ? left : right; }
    inline int msb(uint32_t value) const { return 31 - __builtin_clz(value); }
    inline int small(int right, int length = B) const {
        uint32_t window = mask[right] & ((1u << length) - 1);
        return right - msb(window);
    }

    inline void build(const vector<int> &input) {
        values = &input;
        n = sz(input);
        mask.assign(n, 0);
        if (!n) {
            blocks = 0;
            table.clear();
            return;
        }
        uint32_t current_mask = 0;
        FER(i, 0, n) {
            current_mask = (current_mask << 1) & FULL_MASK;
            while (current_mask and op(i, i - msb(current_mask & -current_mask)) == i) current_mask &= current_mask - 1;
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
        FER(i, 0, blocks) table[i] = small(B * i + B - 1);
        for (int level = 1; (1 << level) <= blocks; ++level) {
            int length = 1 << level, half = length >> 1;
            FER(i, 0, blocks - length + 1) { table[blocks * level + i] = op(table[blocks * (level - 1) + i], table[blocks * (level - 1) + i + half]); }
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
            answer = op(answer, op(table[blocks * level + first_block], table[blocks * level + last_block - (1 << level) + 1]));
        }
        return answer;
    }
};

using vi = vector<int>;
using vvi = vector<vi>;

// mn = true: arbol de minimos (padres menores); false: arbol de maximos.
vi cartParent(const vvi &g, bool mn) {
    int n = sz(g);
    vi par(n, -1), rt(n, -1);
    vector<char> on(n);
    struct DSU {
        vi p, siz;
        DSU(int n) : p(n), siz(n, 1) { iota(all(p), 0); }
        int find(int x) { return p[x] == x ? x : p[x] = find(p[x]); }
        void unite(int a, int b) {
            a = find(a), b = find(b);
            if (a == b) return;
            if (siz[a] < siz[b]) swap(a, b);
            p[b] = a;
            siz[a] += siz[b];
        }
    } d(n);

    FER(step, 0, n) {
        int v = mn ? n - 1 - step : step;
        on[v] = 1;
        vi roots;
        roots.reserve(sz(g[v]));
        for (int u : g[v])
            if (on[u]) roots.pb(rt[d.find(u)]);
        for (int u : roots) par[u] = v;
        for (int u : g[v])
            if (on[u]) d.unite(v, u);
        rt[d.find(v)] = v;
    }
    return par;
}

struct LCA {
    vi first, euler, edep;
    RMQ rmq;

    void dfs(const vvi &g, int u, int p, int d) {
        first[u] = sz(euler);
        euler.pb(u);
        edep.pb(d);
        for (int v : g[u]) {
            if (v == p) continue;
            dfs(g, v, u, d + 1);
            euler.pb(u);
            edep.pb(d);
        }
    }

    void build(const vvi &g, int root) {
        int n = sz(g);
        first.assign(n, -1);
        euler.clear();
        edep.clear();
        dfs(g, root, -1, 0);
        rmq.build(edep);
    }

    int query(int u, int v) const {
        int l = first[u], r = first[v];
        if (l > r) swap(l, r);
        return euler[rmq.query_index(l, r)];
    }
};

struct Splitter {
    int n;
    vi L, R;
    LCA mn, mx;

    void build(const vvi &g) {
        n = sz(g);
        vi pm = cartParent(g, true);
        vi px = cartParent(g, false);
        vvi a(n), b(n);
        int rm = -1, rx = -1;
        FER(v, 0, n) {
            if (pm[v] < 0)
                rm = v;
            else
                a[pm[v]].pb(v);
            if (px[v] < 0)
                rx = v;
            else
                b[px[v]].pb(v);
        }
        mn.build(a, rm);
        mx.build(b, rx);
        L.assign(n, -1);
        R.assign(n, n);
        vi st;
        st.reserve(n);
        st.pb(0);
        FER(y, 1, n) {
            while (!st.empty() and mn.query(st.back(), y) < st.back()) {
                R[st.back()] = y;
                st.pop_back();
            }
            st.pb(y);
        }
        st.clear();
        st.pb(n - 1);
        IFR(x, n - 2, 0) {
            while (!st.empty() and mx.query(x, st.back()) > st.back()) {
                L[st.back()] = x;
                st.pop_back();
            }
            st.pb(x);
        }
    }
    inline bool ok(int l, int r) const { return 0 <= l and l <= r and r < n and L[r] < l and r < R[l]; }
};

} // namespace tree_interval
