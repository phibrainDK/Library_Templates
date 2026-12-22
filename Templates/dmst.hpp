// Directed MST (Chu-Liu/Edmonds, Tarjan O(m log n) with lazy leftist heaps).
// Faithful portable transcription of cf.cpp (AC). The old pointer-based heap
// (bench_dmst/dmst_old.cpp) is kept only as a bug reference: it mixes vertices
// and edge ids in one path stack and writes state[edge_id], which corrupts
// memory (crash/hang). This version fixes that and uses a single vector pool.
//
// Usage:
//   DMST dm;
//   dm.n = n; dm.root = root;
//   dm.e.push_back({u, v, w});   // 0-based vertices
//   long long ans = dm.solve();  // -1 if no arborescence rooted at root
//
// Notes:
//   - Self-loops and edges into root are ignored while building heaps.
//   - Edge weights are long long; vertex ids are int.
//   - solve() clears its internal heap pool, so one DMST can be reused.
#pragma once
#include <bits/stdc++.h>
using namespace std;

using ll = long long;

struct DMST {
    struct Edge {
        int u, v;
        ll w;
    };
    struct Node {
        int id = -1, l = 0, r = 0, d = 1;
        ll val = 0, lz = 0;
    };
    int n = 0, root = 0;
    vector<Edge> e;
    vector<Node> pool;

    void push_heap(int x) {
        if (!x) return;
        ll z = pool[x].lz;
        if (!z) return;
        pool[x].val += z;
        pool[x].lz = 0;
        if (pool[x].l) pool[pool[x].l].lz += z;
        if (pool[x].r) pool[pool[x].r].lz += z;
    }

    int meld_heap(int a, int b) {
        if (!a) return b;
        if (!b) return a;
        push_heap(a);
        push_heap(b);
        if (pool[a].val > pool[b].val) swap(a, b);
        pool[a].r = meld_heap(pool[a].r, b);
        if (pool[pool[a].l].d < pool[pool[a].r].d) swap(pool[a].l, pool[a].r);
        pool[a].d = pool[pool[a].r].d + 1;
        return a;
    }

    int new_node(int id, ll w) {
        Node nd;
        nd.id = id;
        nd.val = w;
        pool.push_back(nd);
        return (int)pool.size() - 1;
    }

    ll solve() {
        pool.clear();
        pool.reserve(e.size() + 1);
        pool.push_back(Node());
        pool[0].d = 0;
        vector<int> head(n, 0), dsu(n), state(n, 0), from(n, -1), loc(n, -1);
        vector<ll> cost(n, 0);
        for (int i = 0; i < n; ++i) dsu[i] = i;
        auto find_root = [&](int x) {
            int r = x;
            while (dsu[r] != r) r = dsu[r];
            while (dsu[x] != r) {
                int nxt = dsu[x];
                dsu[x] = r;
                x = nxt;
            }
            return r;
        };
        for (int i = 0; i < (int)e.size(); ++i) {
            int u = e[i].u, v = e[i].v;
            if (u == v || v == root) continue;
            head[v] = meld_heap(head[v], new_node(i, e[i].w));
        }
        ll ans = 0;
        state[root] = 2;
        vector<int> stk;
        stk.reserve(n);
        for (int s = 0; s < n; ++s) {
            if (state[s]) continue;
            int rs = find_root(s);
            if (rs != s) {
                state[s] = 2;
                continue;
            }
            int u = s;
            stk.clear();
            while (state[u] != 2) {
                if (state[u] == 0) {
                    state[u] = 1;
                    loc[u] = (int)stk.size();
                    stk.push_back(u);
                }
                if (!head[u]) return -1;
                push_heap(head[u]);
                int eid = pool[head[u]].id;
                ll w = pool[head[u]].val;
                head[u] = meld_heap(pool[head[u]].l, pool[head[u]].r);
                int v = find_root(e[eid].u);
                if (v == u) continue;
                from[u] = v;
                cost[u] = w;
                ans += w;
                if (state[v] == 0) {
                    u = v;
                    continue;
                }
                if (state[v] == 2) break;
                int j = loc[v];
                for (int k = j; k < (int)stk.size(); ++k) {
                    int x = stk[k];
                    if (head[x]) pool[head[x]].lz += -cost[x];
                }
                for (int k = j; k < (int)stk.size(); ++k) {
                    int x = stk[k];
                    if (x == u) continue;
                    head[u] = meld_heap(head[u], head[x]);
                    head[x] = 0;
                    dsu[x] = u;
                    state[x] = 2;
                    loc[x] = -1;
                }
                stk.resize(j + 1);
                stk[j] = u;
                loc[u] = j;
            }
            for (int x : stk) {
                state[x] = 2;
                loc[x] = -1;
            }
            stk.clear();
        }
        return ans;
    }
};
