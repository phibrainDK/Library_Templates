#!/bin/bash
set -euo pipefail
ulimit -s unlimited
cd "$(dirname "$0")"
d=/tmp/bench_number_theory
mkdir -p "$d"
g++ -O2 -std=c++17 -x c++ -o "$d/bench" - <<'CPP'
#include "../../Templates/number_theory.hpp"
int main(int argc, char **argv) {
    string mode = argv[1];
    long long n = stoll(argv[2]);
    if (mode == "pi") cout << nt::prime_pi(n) << '\n';
    else if (mode == "sums") {
        nt::LinearSieve s(1000000);
        cout << nt::mertens(s)(n) << " " << (long long)nt::totient_sum(s)(n) << '\n';
    } else {
        if (n > INT_MAX) return 1;
        int cnt = 0, last = 0;
        long long checksum = 0;
        auto sample = [&](int p) {
            if (cnt % 500 == 0) checksum += p;
            ++cnt;
            last = p;
        };
        if (mode == "stream") nt::for_each_prime(n, sample);
        else for (auto p : nt::sieve(n)) sample(p);
        cout << cnt << " " << last << " " << checksum << '\n';
    }
}
CPP
run_case() {
    /usr/bin/time -f "$1 $2 %e s %M KiB" timeout 45 "$d/bench" "$1" "$2" | tee "$d/$1-$2.out"
}
n=${1:-1000000000}
run_case stream "$n"
run_case vector "$n"
cmp "$d/stream-$n.out" "$d/vector-$n.out"
run_case pi "$n"
test "$(cut -d' ' -f1 "$d/stream-$n.out")" = "$(cat "$d/pi-$n.out")"
run_case pi 1000000000000
run_case sums 1000000000
