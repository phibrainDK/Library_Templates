#!/bin/bash
# bash bench_fps.sh [n] [modulo] [repeticiones]
set -eu
ulimit -s unlimited
ulimit -c 0
cd "$(dirname "$0")"
n=${1:-500000}
p=${2:-998244353}
d=/tmp/fps-$n-$p
mkdir -p "$d"
g++ -O2 -std=c++17 -DNTT_POLY_MOD=$p -x c++ -o "$d/bench" - <<'CPP'
#include "../../Templates/ntt_poly.hpp"

int main(int argc, char **argv) {
    using V = vector<Mint>;
    int n = atoi(argv[1]);
    string op = argv[2];
    assert(n >= 2);
    mt19937 rng(42);
    V a(n), b(n), w(n), v(n);
    for (auto &x : a) x = rng();
    for (auto &x : b) x = rng();
    for (auto &x : w) x = rng();
    b[0] = 0, b[1] = 3;
    if (op == "shift" or op == "dual") b[0] = 7;
    poly f(a), g(b);
    auto read_vec = [&](string path) {
        V u(n);
        ifstream in(path, ios::binary);
        if (!in.read((char *)u.data(), n * sizeof(Mint))) exit(2);
        return u;
    };
    if (op == "check") {
        auto h = g.compose(poly(read_vec("revert.bin")), n);
        assert(h.a == poly({0, 1}).a);
        cout << "g(revert(g)) = x OK\n";
        return 0;
    }
    auto start = chrono::steady_clock::now();
    if (op == "revert") v = g.revert(n).a;
    else if (op == "projection" or op == "dual") v = g.power_projection(w);
    else v = f.compose(g, n).a;
    double t = chrono::duration<double>(chrono::steady_clock::now() - start).count();
    cout << mod << " n=" << n << " " << op << " " << t << "s" << endl;
    v.resize(n);
    if (op == "projection" or op == "dual") {
        auto c = read_vec(op == "dual" ? "shift.bin" : "compose.bin");
        assert(inner_product(w.begin(), w.end(), c.begin(), Mint(0)) ==
               inner_product(a.begin(), a.end(), v.begin(), Mint(0)));
        cout << "dual OK\n";
    }
    ofstream out(op + ".bin", ios::binary);
    out.write((char *)v.data(), n * sizeof(Mint));
}
CPP
cd "$d"
exec > >(tee timings.log) 2>&1
for ((i=0;i<${3:-1};++i)); do
    for op in compose projection revert shift dual check; do
        /usr/bin/time -f '%M KiB' timeout 45 ./bench "$n" "$op"
    done
done
