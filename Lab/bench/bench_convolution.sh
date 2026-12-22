#!/bin/bash
# bash bench_convolution.sh [nombre_de_problema ...]
set -eu
ulimit -s unlimited
ulimit -c 0
cd "$(dirname "$0")"
mkdir -p /tmp/trans
g++ -O2 -std=c++17 ../scripts/stress/convolution_lc.cpp -o /tmp/trans/lc
python3 - "$@" <<'PY'
import hashlib, json, re, shutil, subprocess, sys
from pathlib import Path

lc = Path('../../../LC/library-checker-problems')
base = Path('/tmp/trans')
problems = """
bitwise_xor_convolution bitwise_and_convolution subset_convolution exp_of_set_power_series
kth_term_of_linearly_recurrent_sequence
pow_of_formal_power_series
sqrt_of_formal_power_series sqrt_of_formal_power_series_sparse
gcd_convolution lcm_convolution min_plus_convolution_convex_convex min_plus_convolution_convex_arbitrary
composition_of_formal_power_series_large compositional_inverse_of_formal_power_series_large
mul_mod2n_convolution mul_modp_convolution multivariate_convolution multivariate_convolution_cyclic
"""
failed = 0
if (lc/'math/min_plus_convolution_concave_arbitrary/info.toml').exists():
    problems += ' min_plus_convolution_concave_arbitrary'
for name in sys.argv[1:] or problems.split():
    if name not in problems.split():
        sys.exit('Problema desconocido: ' + name)
    p, d = lc/'math'/name, base/name
    hashes = json.loads((p/'hash.json').read_text())
    shutil.copytree(p/'gen', d/'gen', dirs_exist_ok=True)
    params = re.findall(r'^ +([A-Z0-9_]+) *= *([0-9_]+)', (p/'info.toml').read_text(), re.M)
    (d/'params.h').write_text(''.join(f'#define {k} {v.replace("_","")}LL\n' for k,v in params))
    def valid(f):
        return f.exists() and hashlib.sha256(f.read_bytes()).hexdigest() == hashes[f.name]
    cases = []
    for f in (d/'gen').glob('*.in'):
        if f.name in hashes:
            f.write_bytes(f.read_bytes().replace(b'\r\n', b'\n'))
            cases.append(f)
    generators = ['max_random','twos','threes','dim1','dim2','large','n_equals','p_max','hack','hack2','overflow','near_65536']
    sqrt = name.startswith('sqrt_of_formal_power_series')
    if sqrt:
        subprocess.run(['g++','-std=c++17','-O2','-I'+str(lc/'common'),p/'checker.cpp','-o',d/'checker'],check=True)
    full = sqrt or name == 'pow_of_formal_power_series'
    if full:
        generators = sorted(f.stem for f in (d/'gen').glob('*.cpp'))
    for g in generators:
        if not (d/'gen'/(g+'.cpp')).exists():
            continue
        compiled = False
        seeds = range(100) if full else range(1)
        for seed in seeds:
            f = d/f'{g}_{seed:02}.in'
            if f.name not in hashes:
                break
            if not valid(f):
                if not compiled:
                    subprocess.run(['g++','-std=c++17','-O2','-I'+str(lc/'common'),d/'gen'/(g+'.cpp'),'-o',d/'g'],check=True)
                    compiled = True
                with f.open('wb') as out:
                    subprocess.run([d/'g',str(seed)],stdout=out,check=True,timeout=45)
            cases.append(f)
    for f in cases:
        if not valid(f):
            sys.exit('Input invalido: ' + str(f))
        out = d/(f.stem+'.out')
        with f.open() as inp, out.open('w') as dst:
            run = subprocess.run(['/usr/bin/time','-f','%es %MKiB','timeout','45',base/'lc',name],
                                 stdin=inp, stdout=dst, stderr=subprocess.PIPE)
        if sqrt:
            # Puede haber varias raices. El checker calcula la existencia y verifica g^2.
            check = subprocess.run([d/'checker',f,out,'/dev/null'],capture_output=True,timeout=45)
            ok = not run.returncode and not check.returncode
            if not ok: print(check.stderr.decode())
        else:
            ok = not run.returncode and valid(out)
        failed += not ok
        print(name, f.stem, 'OK' if ok else 'FAIL', run.stderr.decode().strip(), flush=True)
sys.exit(bool(failed))
PY
