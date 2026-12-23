#!/usr/bin/env bash
set -euo pipefail
ulimit -s unlimited
cd "$(dirname "$0")/.."
out=$(mktemp -d /tmp/tk-check.XXXXXX)
title() {
    if [[ -t 1 && -z ${NO_COLOR:-} && ${TERM:-} != dumb ]]; then
        printf '\033[1;36m%s\033[0m\n' "$1"
    else
        echo "$1"
    fi
}
title "Verificación de plantillas"
echo "  Resultados   $out"
if command -v node >/dev/null; then
    node tools/test.cjs Templates "$out"
else
    # Windows Node can write directly to the Linux temp directory via WSL.
    node.exe tools/test.cjs Templates "$(wslpath -w "$out")"
fi
(
    cd "$out"
    printf '#include <bits/stdc++.h>\n#include <ext/pb_ds/assoc_container.hpp>\n#include <ext/pb_ds/tree_policy.hpp>\n' > std.hpp
    g++ -O2 -std=c++17 -x c++-header std.hpp -o std.hpp.gch
    printf '%s\n' *.cpp | xargs -P 4 -n 1 bash -c 'g++ -O2 -std=c++17 -include std.hpp -fsyntax-only "$0" 2>"$0.log" || { cat "$0.log"; exit 1; }'
)
title "C++17  ·  OK"
title "Pruebas base"
for test in number_theory fft bflow_mcmf_api matrix matrix_algebra; do
    g++ -O2 -std=c++17 "Lab/scripts/stress/$test"_test.cpp -o "$out/$test"
    printf '  %-16s ' "$test"
    timeout 45 "$out/$test" 2>&1
done
