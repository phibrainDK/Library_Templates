#!/bin/bash
set -euo pipefail
ulimit -s unlimited
cd "$(dirname "$0")"
p=${NTT_POLY_MOD:-1000003}
bin=/tmp/bench_ntt_factor_$p
g++ -std=c++17 -O2 -DNTT_POLY_MOD="$p" -x c++ -o "$bin" - <<'CPP'
#include "../../Templates/ntt_poly.hpp"
typedef int ll;
#define FER(i, a, b) for (ll i = (a); i < (b); ++i)
int main(int argc, char **argv) {
    ll n = atoi(argv[1]);
    string mode = argv[2];
    mt19937 rng(43);
    auto gen = [&](ll d) {
        vector<Mint> a(d + 1);
        for (auto &x : a) x = rng();
        a[d] = 1;
        return poly(move(a));
    };
    poly f = gen(n), g = gen(n - 1), a = gen(n - 1);
    if (mode == "roots") {
        vector<Mint> points(n);
        iota(points.begin(), points.end(), 0);
        vector<poly> tree(4 * n);
        f = f.build(tree, 1, 0, n - 1, points);
    }
    auto start = chrono::steady_clock::now();
    int result = 0;
    if (mode == "gcd") result = f.gcd(g).deg();
    if (mode == "euclid") {
        while (!g.is_zero()) {
            f %= g;
            swap(f, g);
        }
        result = f.deg();
    }
    if (mode == "compose") result = a.composition_mod(g, f).coef(0).v;
    if (mode == "roots") result = length_of(f.roots());
    if (mode == "factor") result = length_of(f.factorize());
    if (mode == "pow") result = a.pow_mod(mod, f).coef(0).v;
    double seconds = chrono::duration<double>(chrono::steady_clock::now() - start).count();
    cout << mod << " " << n << " " << mode << " " << seconds << "s result=" << result << endl;
}
CPP
for n in "${@:-1024}"; do
    for mode in ${MODES:-gcd euclid pow compose roots factor}; do
        timeout 45 "$bin" "$n" "$mode" | tee -a "$bin.out"
    done
done
