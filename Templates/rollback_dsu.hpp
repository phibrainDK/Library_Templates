// Rollback DSU (undo-able union-find).
// Historia de cambios; snapshot() + rollback(snap) permite volver atras.
#pragma once
#include <bits/stdc++.h>
using namespace std;

struct RollbackDSU {
    vector<int> p, sz;
    vector<array<int, 3>> hist;  // {root_chico, root_grande, size_grande_antes}
    int components;

    RollbackDSU(int n = 0) { init(n); }

    inline void init(int n) {
        p.resize(n);
        sz.assign(n, 1);
        hist.clear();
        components = n;
        iota(p.begin(), p.end(), 0);
    }

    inline int find(int x) {
        while (x != p[x]) x = p[x];
        return x;
    }

    inline bool unite(int a, int b) {
        a = find(a);
        b = find(b);
        if (a == b) return false;
        if (sz[a] < sz[b]) swap(a, b);
        hist.push_back({b, a, sz[a]});
        p[b] = a;
        sz[a] += sz[b];
        components--;
        return true;
    }

    inline int snapshot() const { return (int)hist.size(); }

    inline void rollback(int snap) {
        while ((int)hist.size() > snap) {
            auto [child, parent, old_size] = hist.back();
            hist.pop_back();
            p[child] = child;
            sz[parent] = old_size;
            components++;
        }
    }

    inline bool same(int a, int b) { return find(a) == find(b); }
    inline int size(int x) { return sz[find(x)]; }
    inline int count_components() const { return components; }
};
