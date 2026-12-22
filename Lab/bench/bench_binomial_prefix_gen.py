import random
import sys

rng = random.Random(42)
t, m = map(int, sys.argv[1:3]) if len(sys.argv) > 2 else (100000, 100000)
mode = sys.argv[3] if len(sys.argv) > 3 else "random"
print(t)
for i in range(t):
    n = rng.randrange(10**18 + 1)
    k = rng.randrange(m + 1)
    if mode == "same":
        k = m
    elif mode == "gap":
        k = m if i == 0 else k % 100
    elif mode == "row":
        n = 10**18
    print(n, k)
