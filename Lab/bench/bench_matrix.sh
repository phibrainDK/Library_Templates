#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d /tmp/bench_matrix.XXXXXX)
echo "Resultados   $out"
for mode in portable auto; do
    flags=()
    if [[ $mode == portable ]]; then flags=(-DMAT_PORTABLE); fi
    g++ -std=c++17 -O2 "${flags[@]}" bench_matrix.cpp -o "$out/$mode"
    echo "$mode"
    timeout 45 "$out/$mode" "$@" | tee "$out/$mode.txt"
done
