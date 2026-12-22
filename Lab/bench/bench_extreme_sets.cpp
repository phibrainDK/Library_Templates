// Runner de benchmark para ExtremeSetsTree.
// Lee: n m, luego m lineas "u v w" (0-based). Imprime tiempo y conteos.
#include <bits/stdc++.h>
using namespace std;
#include "../../Templates/extreme_sets_tree.hpp"

int main() {
    int n, m;
    if (!(cin >> n >> m)) return 0;
    vector<ExtremeSetsTree::Edge> es(m);
    for (auto &e : es) cin >> e.u >> e.v >> e.w;
    auto t0 = chrono::steady_clock::now();
    ExtremeSetsTree est;
    est.build(n, es);
    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    int internal = 0;
    for (int u = n; u < est.tot; ++u)
        if (est.alive[u] and u != est.root) ++internal;
    printf("n=%d m=%d nodes=%d internal=%d root=%d time=%.3f\n", n, m, est.tot, internal, est.root, sec);
    return 0;
}
