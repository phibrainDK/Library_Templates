#!/bin/bash
set -eu
ulimit -s unlimited
cd "$(dirname "$0")"
d=/tmp/yconv
mkdir -p "$d"
g++ -O2 -std=c++17 -x c++ -o "$d/bench" - <<'CPP'
#pragma GCC optimize("O3,unroll-loops")
#include "../../Templates/ntt_poly.hpp"
template<class T>
void bench(char **argv) {
    int n = atoi(argv[1]), m = atoi(argv[2]);
    mt19937 gen(42);
    vector<T> a(n), b(m);
    for (auto &x : a) x = gen();
    for (auto &x : b) x = gen();
    auto start = chrono::steady_clock::now();
    auto c = string(argv[3]) == "crt" ? ntt::multiply_crt(a, b, false) : a * b;
    double time = chrono::duration<double>(chrono::steady_clock::now() - start).count();
    unsigned long long h = 0;
    for (auto x : c) h = h * 1000003 + x.v;
    cerr << n << " x " << m << " " << argv[3] << " " << time << "s ";
    cout << h << '\n';
}
int main(int argc, char **argv) {
    if (string(argv[3]) == "dynamic") {
        DMint::set_mod(atoi(argv[4]));
        bench<DMint>(argv);
    } else bench<Modular<998244353>>(argv);
}
CPP
for n in "${@:-16777216}"; do
    for mode in auto dynamic crt; do
        /usr/bin/time -f '%M KiB' timeout 45 "$d/bench" "$n" "$n" "$mode" 998244353 > "$d/$mode.hash"
    done
    cmp "$d/auto.hash" "$d/dynamic.hash"
    cmp "$d/auto.hash" "$d/crt.hash"
done
