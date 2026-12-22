// Segment Tree Beats: range chmin / chmax / add / assign + range sum.
// O((n + q) log n) amortizado. Transcripcion fiel de cf.cpp.
#pragma once
#include <bits/stdc++.h>
using namespace std;

using ll = long long;

struct SegBeats {
    static const ll INFLL = (ll)4000000000000000000LL;

    struct Node {
        ll fmx, fmn, smx, smn, cmx, cmn;
        ll sum, lval, add;
        Node() {}
        inline void clear() { lval = INFLL; add = 0; }
        // Une dos hijos; el resultado queda sin lazy pendiente.
        static inline Node merge(Node a, const Node &b) {
            if (a.fmx < b.fmx) {
                a.cmx = 0;
                a.smx = a.fmx;
                a.fmx = b.fmx;
            }
            if (a.fmx == b.fmx) {
                a.cmx += b.cmx;
                a.smx = max(a.smx, b.smx);
            } else {
                a.smx = max(a.smx, b.fmx);
            }
            if (a.fmn > b.fmn) {
                a.cmn = 0;
                a.smn = a.fmn;
                a.fmn = b.fmn;
            }
            if (a.fmn == b.fmn) {
                a.cmn += b.cmn;
                a.smn = min(a.smn, b.smn);
            } else {
                a.smn = min(a.smn, b.fmn);
            }
            a.sum += b.sum;
            a.clear();
            return a;
        }
        // Sube el minimo a x (chmax directo, requiere smn > x).
        inline void raise_min(ll x) {
            sum += (x - fmn) * cmn;
            if (fmx == fmn) fmx = x;
            if (smx == fmn) smx = x;
            fmn = x;
            if (lval != INFLL and lval < x) lval = x;
        }
        // Baja el maximo a x (chmin directo, requiere smx < x).
        inline void lower_max(ll x) {
            sum += (x - fmx) * cmx;
            if (fmn == fmx) fmn = x;
            if (smn == fmx) smn = x;
            fmx = x;
            if (lval != INFLL and lval > x) lval = x;
        }
    };

    int n = 0;
    vector<Node> t;

    SegBeats() {}
    SegBeats(int n_) { init(n_); }
    SegBeats(const vector<ll> &a) { build(a); }

    void init(int n_) {
        n = n_;
        t.assign(4 * max(1, n) + 4, Node());
        for (auto &x : t) x.clear();
    }

    // Construye desde arreglo en O(n). Todo en 0 si a esta vacio.
    void build(const vector<ll> &a) {
        init((int)a.size());
        if (n) build_rec(a, 1, 0, n);
    }

    void range_chmin(int l, int r, ll v) { upd_min(l, r, v, 1, 0, n); }
    void range_chmax(int l, int r, ll v) { upd_max(l, r, v, 1, 0, n); }
    void range_add(int l, int r, ll v) { upd_add(l, r, v, 1, 0, n); }
    void range_assign(int l, int r, ll v) { upd_assign(l, r, v, 1, 0, n); }
    ll range_sum(int l, int r) { return qry_sum(l, r, 1, 0, n); }
    int size() const { return n; }

  private:
    inline void apply_pro(const Node &val, int id) {
        if (val.fmx < t[id].fmx) t[id].lower_max(val.fmx);
        if (val.fmn > t[id].fmn) t[id].raise_min(val.fmn);
    }

    inline void apply_add(ll val, int id, int l, int r) {
        t[id].fmx += val;
        t[id].fmn += val;
        if (t[id].smx != -INFLL) t[id].smx += val;
        if (t[id].smn != INFLL) t[id].smn += val;
        t[id].sum += val * (r - l);
        if (t[id].lval != INFLL)
            t[id].lval += val;
        else
            t[id].add += val;
    }

    inline void apply_assign(ll val, int id, int l, int r) {
        t[id].fmx = val;
        t[id].fmn = val;
        t[id].smx = -INFLL;
        t[id].smn = INFLL;
        t[id].cmx = r - l;
        t[id].cmn = r - l;
        t[id].sum = val * (r - l);
        t[id].lval = val;
        t[id].add = 0;
    }

    inline void push(int id, int l, int r) {
        int mid = (l + r) >> 1;
        if (t[id].lval != INFLL) {
            apply_assign(t[id].lval, id << 1, l, mid);
            apply_assign(t[id].lval, id << 1 | 1, mid, r);
            t[id].lval = INFLL;
            return;
        }
        if (t[id].add) {
            apply_add(t[id].add, id << 1, l, mid);
            apply_add(t[id].add, id << 1 | 1, mid, r);
            t[id].add = 0;
        }
        apply_pro(t[id], id << 1);
        apply_pro(t[id], id << 1 | 1);
    }

    void upd_min(int x, int y, ll val, int id, int l, int r) {
        if (x >= r or y <= l or t[id].fmx <= val) return;
        if (x <= l and r <= y and t[id].smx < val and t[id].fmx > val) {
            t[id].lower_max(val);
            return;
        }
        push(id, l, r);
        int mid = (l + r) >> 1;
        upd_min(x, y, val, id << 1, l, mid);
        upd_min(x, y, val, id << 1 | 1, mid, r);
        t[id] = Node::merge(t[id << 1], t[id << 1 | 1]);
    }

    void upd_max(int x, int y, ll val, int id, int l, int r) {
        if (x >= r or y <= l or t[id].fmn >= val) return;
        if (x <= l and r <= y and t[id].smn > val and t[id].fmn < val) {
            t[id].raise_min(val);
            return;
        }
        push(id, l, r);
        int mid = (l + r) >> 1;
        upd_max(x, y, val, id << 1, l, mid);
        upd_max(x, y, val, id << 1 | 1, mid, r);
        t[id] = Node::merge(t[id << 1], t[id << 1 | 1]);
    }

    void upd_add(int x, int y, ll val, int id, int l, int r) {
        if (x >= r or y <= l) return;
        if (x <= l and r <= y) {
            apply_add(val, id, l, r);
            return;
        }
        push(id, l, r);
        int mid = (l + r) >> 1;
        upd_add(x, y, val, id << 1, l, mid);
        upd_add(x, y, val, id << 1 | 1, mid, r);
        t[id] = Node::merge(t[id << 1], t[id << 1 | 1]);
    }

    void upd_assign(int x, int y, ll val, int id, int l, int r) {
        if (x >= r or y <= l) return;
        if (x <= l and r <= y) {
            apply_assign(val, id, l, r);
            return;
        }
        push(id, l, r);
        int mid = (l + r) >> 1;
        upd_assign(x, y, val, id << 1, l, mid);
        upd_assign(x, y, val, id << 1 | 1, mid, r);
        t[id] = Node::merge(t[id << 1], t[id << 1 | 1]);
    }

    ll qry_sum(int x, int y, int id, int l, int r) {
        if (x >= r or y <= l) return 0;
        if (x <= l and r <= y) return t[id].sum;
        push(id, l, r);
        int mid = (l + r) >> 1;
        ll left = qry_sum(x, y, id << 1, l, mid);
        ll right = qry_sum(x, y, id << 1 | 1, mid, r);
        return left + right;
    }

    void build_rec(const vector<ll> &a, int id, int l, int r) {
        if (l + 1 == r) {
            t[id].sum = a[l];
            t[id].cmx = t[id].cmn = 1;
            t[id].fmx = t[id].fmn = a[l];
            t[id].smx = -INFLL;
            t[id].smn = INFLL;
            t[id].clear();
            return;
        }
        int mid = (l + r) >> 1;
        build_rec(a, id << 1, l, mid);
        build_rec(a, id << 1 | 1, mid, r);
        t[id] = Node::merge(t[id << 1], t[id << 1 | 1]);
    }
};
