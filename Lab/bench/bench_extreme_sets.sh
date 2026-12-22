#!/usr/bin/env bash
# Benchmark de lib/extreme_sets_tree.hpp y lib/md_contraction_tree.hpp.
# Uso: ./bench_extreme_sets.sh [mode] [n] [seed] [extreme|md]
# Requiere g++ (WSL). Guarda entrada/binario/salida en /tmp.
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
mode="${1:-0}"
n="${2:-1000}"
seed="${3:-42}"
impl="${4:-extreme}"
ulimit -s unlimited 2>/dev/null || true
python3 "$dir/bench_extreme_sets_gen.py" "$mode" "$n" "$seed" > /tmp/bench_extreme_sets.in
if [ "$impl" = "mao" ]; then
    echo "aviso: 'mao' fue reemplazado por 'md' (minimum degree ordering)" >&2
    impl=md
fi
if [ "$impl" = "md" ]; then
    src="$dir/bench_md_tree.cpp"
    bin=/tmp/bench_md_tree
else
    src="$dir/bench_extreme_sets.cpp"
    bin=/tmp/bench_extreme_sets
fi
g++ -O2 -std=c++17 -I "$dir" -o "$bin" "$src"
/usr/bin/time -f "elapsed=%e memory_kb=%M" "$bin" < /tmp/bench_extreme_sets.in
