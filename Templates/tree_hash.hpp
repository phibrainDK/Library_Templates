// Tree canonical hash (unrooted). Usa centro(s) del arbol y hashing
// de multiset de IDs de subarboles. O(n log n) por arbol.
#pragma once
#include <bits/stdc++.h>
using namespace std;

struct TreeHasher {
    map<vector<int>, int> mp;
    int nxt = 1;

    inline int get_id(vector<int> v) {
        sort(v.begin(), v.end());
        auto it = mp.find(v);
        if (it != mp.end()) return it->second;
        return mp[v] = nxt++;
    }

    inline vector<int> centers(const vector<vector<int>> &g) {
        int n = (int)g.size();
        if (n == 1) return {0};
        vector<int> deg(n);
        queue<int> q;
        for (int u = 0; u < n; ++u) {
            deg[u] = (int)g[u].size();
            if (deg[u] <= 1) q.push(u);
        }
        int left = n;
        while (left > 2) {
            int cnt = (int)q.size();
            while (cnt--) {
                int u = q.front(); q.pop();
                --left;
                for (int v : g[u]) {
                    if (--deg[v] == 1) q.push(v);
                }
            }
        }
        vector<int> c;
        while (!q.empty()) {
            c.push_back(q.front()); q.pop();
        }
        return c;
    }

    inline int rooted(const vector<vector<int>> &g, int root, int banned = -1) {
        int n = (int)g.size();
        vector<int> par(n, -1), order;
        par[root] = banned;
        vector<int> st = {root};
        while (!st.empty()) {
            int u = st.back(); st.pop_back();
            order.push_back(u);
            for (int v : g[u]) {
                if (v == par[u]) continue;
                par[v] = u;
                st.push_back(v);
            }
        }
        vector<int> id(n);
        for (int i = (int)order.size() - 1; i >= 0; --i) {
            int u = order[i];
            vector<int> child;
            for (int v : g[u])
                if (par[v] == u) child.push_back(id[v]);
            id[u] = get_id(child);
        }
        return id[root];
    }

    inline int get(const vector<vector<int>> &g) {
        auto c = centers(g);
        if (c.size() == 1) return rooted(g, c[0]);
        int a = c[0], b = c[1];
        int ida = rooted(g, a, b);
        int idb = rooted(g, b, a);
        return get_id({0, ida, idb});
    }
};
