#!/bin/bash
set -euo pipefail
ulimit -s unlimited
cd "$(dirname "$0")"
out=$(mktemp -d /tmp/bench_matrix_algebra.XXXXXX)
echo "Resultados   $out"
g++ -std=c++17 -O2 bench_matrix_algebra.cpp -o "$out/bench"
timeout 45 "$out/bench" "$@" | tee "$out/results.txt"
