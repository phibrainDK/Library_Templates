#!/usr/bin/env python3
"""Generador de casos para bench_extreme_sets.sh.

Uso: bench_extreme_sets_gen.py [mode] [n] [seed]
  mode 0: arbol aleatorio + aristas extra (conexo)
  mode 1: camino
  mode 2: ciclo
  mode 3: estrella
  mode 4: completo
Salida: n m, luego m lineas "u v w".
"""
import random
import sys


def main() -> None:
    mode = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 1000
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 42
    rng = random.Random(seed)
    edges = []
    if mode == 1:
        edges = [(i, i + 1, rng.randint(1, 10**9)) for i in range(n - 1)]
    elif mode == 2:
        edges = [(i, (i + 1) % n, rng.randint(1, 10**9)) for i in range(n)]
    elif mode == 3:
        edges = [(0, i, rng.randint(1, 10**9)) for i in range(1, n)]
    elif mode == 4:
        edges = [
            (i, j, rng.randint(1, 10**9))
            for i in range(n)
            for j in range(i + 1, n)
        ]
    else:
        edges = [(rng.randrange(i), i, rng.randint(1, 10**9)) for i in range(1, n)]
        extra = min(3 * n, n * (n - 1) // 2 - len(edges))
        for _ in range(max(0, extra)):
            u = rng.randrange(n)
            v = rng.randrange(n)
            if u != v:
                edges.append((u, v, rng.randint(1, 10**9)))
    out = [f"{n} {len(edges)}"]
    out.extend(f"{u} {v} {w}" for u, v, w in edges)
    sys.stdout.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
