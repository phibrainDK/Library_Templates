// Dynamic Convex Hull Trick (max). Insertar lineas y = k*x + m,
// consultar maximo en x. Coordenadas enteras.
#pragma once
#include <bits/stdc++.h>
using namespace std;

using ll = long long;

struct LineContainer {
    struct Line {
        mutable ll k, m, p;
        bool operator<(const Line &o) const {
            // k ordenado al insertar; p ordenado al consultar
            return query_mode ? p < o.p : k < o.k;
        }
    };

    static const ll INF = LLONG_MAX;
    static bool query_mode;
    multiset<Line> lines;

    static ll div(ll a, ll b) { return a / b - ((a ^ b) < 0 and a % b); }

    // x donde a empieza a perder contra b (a.k < b.k)
    template <class It>
    ll intersect(It a, It b) {
        if (b == lines.end()) return INF;
        if (a->k == b->k)
            return a->m > b->m ? INF : -INF;
        return div(b->m - a->m, a->k - b->k);
    }

    void add_line(ll k, ll m) {
        query_mode = false;
        auto z = lines.insert({k, m, 0}), y = z++, x = y;
        while (intersect(y, z) <= intersect(x, y)) {
            z = lines.erase(z);
            if (y == lines.end()) break;
        }
        if (x != lines.begin() && intersect(--x, y) <= intersect(x, z != lines.end() ? z : y)) {
            lines.erase(y);
            return;
        }
        while (x != lines.begin() && intersect(--x, y = x) >= intersect(x, z != lines.end() ? z : y))
            lines.erase(y);
    }

    ll query(ll x) {
        query_mode = true;
        auto it = lines.lower_bound({0, 0, x});
        query_mode = false;
        if (it == lines.begin()) return -INF;
        --it;
        return it->k * x + it->m;
    }
};

bool LineContainer::query_mode = false;
