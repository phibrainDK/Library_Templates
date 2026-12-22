// Runner de benchmark para MdContractionTree.
// Lee: n m, luego m lineas "u v w" (0-based). Imprime tiempo y conteos.
// Uso: bench_md_tree [clean|raw] < entrada
#include <bits/stdc++.h>
using namespace std;
#include "../../Templates/md_contraction_tree.hpp"

int main(int argc, char **argv) {
    bool clean = !(argc > 1 and string(argv[1]) == "raw");
    int n, m;
    if (!(cin >> n >> m)) return 0;
    vector<MdContractionTree::Edge> es(m);
    for (auto &e : es) cin >> e.u >> e.v >> e.w;
    auto t0 = chrono::steady_clock::now();
    MdContractionTree tr;
    tr.build(n, es, clean);
    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    int internal = 0;
    for (int u = n; u < tr.tot; ++u)
        if (tr.alive[u] and u != tr.root) ++internal;
    printf("n=%d m=%d nodes=%d internal=%d root=%d mincut=%lld time=%.3f\n", n, m, tr.tot, internal, tr.root,
           tr.min_cut(), sec);
    return 0;
}
