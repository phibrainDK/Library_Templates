// Li Chao tree para maximizar lineas y = k*x + m sobre un rango de x.
// Coordenadas enteras en [X_MIN, X_MAX].
#pragma once
#include <bits/stdc++.h>
using namespace std;

using ll = long long;

struct LiChao {
    struct Line {
        ll k, m;
        Line(ll _k = 0, ll _m = -(1LL << 62)) : k(_k), m(_m) {}
        ll get(ll x) const { return k * x + m; }
    };

    int n;
    ll xl, xr;
    vector<Line> tree;

    LiChao(ll _xl, ll _xr) {
        xl = _xl;
        xr = _xr;
        n = 1;
        while (n < xr - xl + 1) n <<= 1;
        tree.assign(2 * n, Line());
    }

    void add_line(Line nw) { add_line(1, 0, n - 1, nw); }

    void add_line(int node, int l, int r, Line nw) {
        int m = (l + r) >> 1;
        bool lef = nw.get(xl + l) > tree[node].get(xl + l);
        bool mid = nw.get(xl + m) > tree[node].get(xl + m);
        if (mid) swap(tree[node], nw);
        if (l == r) return;
        if (lef != mid) add_line(node << 1, l, m, nw);
        else add_line(node << 1 | 1, m + 1, r, nw);
    }

    ll query(ll x) { return query(1, 0, n - 1, x); }

    ll query(int node, int l, int r, ll x) {
        ll cur = tree[node].get(x);
        if (l == r) return cur;
        int m = (l + r) >> 1;
        if (x <= xl + m) return max(cur, query(node << 1, l, m, x));
        return max(cur, query(node << 1 | 1, m + 1, r, x));
    }
};
