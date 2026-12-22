// Gomory-Hu tree (algoritmo de Gusfield, sin contracciones).
// Todos los mincut s-t con n-1 maxflows. Transcripcion fiel de cf.cpp (AC).
//
// flow(s, t) debe retornar {valor del maxflow, lado-S} donde lado-S[v] = 1
// si v es alcanzable desde s en la red residual (el flujo debe ser maximal,
// si no el sink quedaria marcado y el arbol sale mal).
#pragma once
#include <bits/stdc++.h>
using namespace std;

using ll = long long;

struct GomoryHu {
    int n = 0;
    vector<int> par;  // arista del arbol: i - par[i]; par[0] = 0 (raiz)
    vector<ll> cut;   // cut[i] = mincut(i, par[i]); cut[0] = 0 (sin uso)

    GomoryHu() {}
    template <typename FlowFn>
    GomoryHu(int n_, FlowFn &&flow) {
        build(n_, flow);
    }

    template <typename FlowFn>
    void build(int n_, FlowFn &&flow) {
        n = n_;
        par.assign(n, 0);
        cut.assign(n, 0);
        for (int s = 1; s < n; ++s) {
            int t = par[s];
            auto res = flow(s, t);
            cut[s] = res.first;
            const vector<char> &vis = res.second;
            for (int i = s + 1; i < n; ++i)
                if (par[i] == t && vis[i]) par[i] = s;
            if (t != 0 && vis[par[t]]) {
                par[s] = par[t];
                par[t] = s;
                swap(cut[s], cut[t]);
            }
        }
    }

    // Adyacencia del arbol: {vecino, mincut}.
    vector<vector<pair<int, ll>>> tree() const {
        vector<vector<pair<int, ll>>> g(n);
        for (int i = 1; i < n; ++i) {
            g[i].push_back({par[i], cut[i]});
            g[par[i]].push_back({i, cut[i]});
        }
        return g;
    }
};
