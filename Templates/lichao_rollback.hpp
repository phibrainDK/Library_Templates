// Li Chao tree con rollback offline.
// Soporta:
//   1. add line ax + b
//   2. query max(a*x + b) en un punto x
//   3. remove line ax + b (puede haber repeticiones)
//
// Uso tipico:
//   - Leer todas las operaciones, asignar intervalos [L, R) a cada linea.
//   - Comprimir coordenadas x de las queries.
//   - LiChao lc; lc.build(xs);
//   - TimeSeg ts; ts.build(q);
//   - Para cada linea: ts.add_line(Line(a, b), L, R);
//   - ts.solve(lc, ans, ops);
//
// Tambien se puede usar LiChao solo con add_line + rollback(sz) para LIFO.

#pragma once
#include <bits/stdc++.h>
using namespace std;

typedef long long ll;
typedef pair<ll, ll> ii;
typedef pair<ll, ii> tri;
typedef vector<ll> vi;
typedef vector<ii> vii;

#define pb push_back
#define ff first
#define ss second
#define tm1 first
#define tm2 second.first
#define tm3 second.second
#define sz(x) ll(x.size())
#define all(v) (v).begin(), (v).end()
#define FER(i, a, b) for (ll i = (a); i < (b); ++i)
#define IFR(i, a, b) for (ll i = (a); i >= (b); i--)

const ll NEG = -(1LL << 60);

struct Line {
    ll a, b;
    Line(ll a = 0, ll b = NEG) : a(a), b(b) {}
    inline ll eval(ll x) const { return a * x + b; }
};

struct LiChao {
    ll n;
    vi xs;
    vector<Line> t;
    vector<pair<int, Line>> hist;

    inline void build(vi &coords) {
        xs = coords;
        n = sz(xs);
        t.assign(n << 2, Line());
        hist.clear();
    }

    inline void apply(ll id, Line nw, ll l, ll r) {
        ll mid = (l + r) >> 1;
        bool left = nw.eval(xs[l]) > t[id].eval(xs[l]);
        bool m = nw.eval(xs[mid]) > t[id].eval(xs[mid]);
        if (m) {
            hist.pb({(int)id, t[id]});
            swap(t[id], nw);
        }
        if (l == r) return;
        if (left != m) apply(id << 1, nw, l, mid);
        else apply(id << 1 | 1, nw, mid + 1, r);
    }

    inline void add_line(Line nw) {
        if (n == 0) return;
        apply(1, nw, 0, n - 1);
    }

    inline ll query(ll x, ll id, ll l, ll r) {
        ll cur = t[id].eval(x);
        if (l == r) return cur;
        ll mid = (l + r) >> 1;
        if (x <= xs[mid]) return max(cur, query(x, id << 1, l, mid));
        return max(cur, query(x, id << 1 | 1, mid + 1, r));
    }

    inline ll query(ll x) {
        if (n == 0) return NEG;
        return query(x, 1, 0, n - 1);
    }

    inline ll get_size() { return sz(hist); }

    inline void rollback(ll sz) {
        while (sz(hist) > sz) {
            int id = hist.back().ff;
            t[id] = hist.back().ss;
            hist.pop_back();
        }
    }
};

struct TimeSeg {
    ll n;
    vector<vector<Line>> seg;

    inline void build(ll m) {
        n = m;
        seg.assign(n << 2, {});
    }

    inline void add_line(Line line, ll L, ll R, ll id, ll l, ll r) {
        if (L >= r or R <= l) return;
        if (L <= l and r <= R) {
            seg[id].pb(line);
            return;
        }
        ll mid = (l + r) >> 1;
        add_line(line, L, R, id << 1, l, mid);
        add_line(line, L, R, id << 1 | 1, mid, r);
    }

    inline void add_line(Line line, ll L, ll R) {
        if (L < R) add_line(line, L, R, 1, 0, n);
    }

    inline void dfs(ll id, ll l, ll r, LiChao &lc, vi &ans, vector<tri> &ops) {
        ll cur = lc.get_size();
        for (auto &line : seg[id]) lc.add_line(line);
        if (l + 1 == r) {
            if (ops[l].tm1 == 2) ans[l] = lc.query(ops[l].tm2);
        } else {
            ll mid = (l + r) >> 1;
            dfs(id << 1, l, mid, lc, ans, ops);
            dfs(id << 1 | 1, mid, r, lc, ans, ops);
        }
        lc.rollback(cur);
    }

    inline void solve(LiChao &lc, vi &ans, vector<tri> &ops) {
        dfs(1, 0, n, lc, ans, ops);
    }
};
