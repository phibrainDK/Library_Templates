import random
import sys

mode = sys.argv[1] if len(sys.argv) > 1 else "main"
rng = random.Random(42)
p = 998244353
if mode == "main":
    cases = [0, 1, p - 1, p, p + 1] + [rng.randrange(p // 2, p) for _ in range(32)]
    print(len(cases), *cases, sep="\n")
elif mode == "mixed":
    cases = []
    for mod in [2, 3, 5, 7, 61, 67, 257, 65537, p, 1000000007, 2013265921,
                1811939329, 2113929217, 1711276033, 1107296257, 9223372036854775783]:
        limit = min(mod - 1, 100000)
        indices = {rng.randrange(limit + 1) for _ in range(100)}
        indices.update([0, 1, 63, 64, 65, 255, 256, 257, limit, mod, mod + 1])
        fact = 1
        for n in range(limit + 1):
            if n:
                fact = fact * n % mod
            if n in indices:
                cases.append((n, mod, fact))
        cases.extend((n, mod, 0) for n in indices if n >= mod)
    rng.shuffle(cases)
    print(len(cases))
    for n, mod, ans in cases:
        print(n, mod)
        print(ans, file=sys.stderr)
else:
    raise SystemExit("Use main or mixed")
