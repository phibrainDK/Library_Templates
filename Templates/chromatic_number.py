# https://judge.yosupo.jp/problem/chromatic_number
n, m = map(int, input().split())
adj = [0] * n

for i in range(m):
    a, b = map(int, input().split())
    if a != b:
        adj[a] |= 1 << b
        adj[b] |= 1 << a


def chromatic(adj):
    n = len(adj)
    dp = [0] * (1 << n)
    pw = [0] * (1 << n)
    tsz = [0] * (1 << n)
    colors = [0] * (n + 1)
    for i in range(1, 1 << n, 1):
        cnt = 0
        for j in range(n):
            if (i & (1 << j)) and (adj[j] & i):
                cnt += 1
        if cnt == 0:
            dp[i] = 1

    for i in range(n):
        for j in range(1 << n):
            if j & (1 << i):
                dp[j] += dp[j ^ (1 << i)]

    for i in range(1 << n):
        pw[i] = dp[i ^ ((1 << n) - 1)]
        tsz[i] = tsz[i >> 1] + (i & 1)

    ans = -1
    for i in range(1, n + 1, 1):
        for j in range(1 << n):
            colors[i] += -pw[j] if tsz[j] & 1 else pw[j]
            pw[j] *= dp[j ^ ((1 << n) - 1)]
        if colors[i] > 0:
            ans = i
            break

    return ans


def add_edges(g, v, cand, p):
    a = g[:]
    for u in cand[:p]:
        a[v] |= 1 << u
        a[u] |= 1 << v
    return a


def remove_vertex(g, bag, v):
    n = len(g)
    ids = [x if x < v else x - 1 for x in range(n)]
    h = [0] * (n - 1)
    b = [bag[x] for x in range(n) if x != v]
    for x in range(n):
        if x == v:
            continue
        for y in range(x + 1, n):
            if y != v and (g[x] >> y & 1):
                a, c = ids[x], ids[y]
                h[a] |= 1 << c
                h[c] |= 1 << a
    return h, b


def identify(g, bag, v, u, cand, p):
    a = add_edges(g, v, cand, p)
    n = len(g)
    ids = [-1] * n
    z = 0
    for x in range(n):
        if x != u:
            ids[x] = z
            z += 1
    ids[u] = ids[v]
    h = [0] * (n - 1)
    b = [None] * (n - 1)
    for x in range(n):
        if x != u:
            b[ids[x]] = bag[x]
    b[ids[v]] = bag[v] + bag[u]
    for x in range(n):
        for y in range(x + 1, n):
            if a[x] >> y & 1:
                c, d = ids[x], ids[y]
                if c != d:
                    h[c] |= 1 << d
                    h[d] |= 1 << c
    return h, b


def coloring(adj, K=None):
    n = len(adj)
    bag = [[i] for i in range(n)]
    ans = [-1] * n
    if K is None:
        K = chromatic(adj)
    while adj:
        v = 0
        cand = [u for u in range(1, len(adj)) if not (adj[v] >> u & 1)]
        all_adj = add_edges(adj, v, cand, len(cand))
        if chromatic(all_adj) == K:
            for x in bag[v]:
                ans[x] = K
            adj, bag = remove_vertex(adj, bag, v)
            K -= 1
        else:
            lo, hi = 0, len(cand)
            while hi - lo > 1:
                mid = (lo + hi) // 2
                cur = add_edges(adj, v, cand, mid)
                if chromatic(cur) == K:
                    lo = mid
                else:
                    hi = mid
            adj, bag = identify(adj, bag, v, cand[hi - 1], cand, hi - 1)

    return ans


ans = chromatic(adj)
print(ans)
# print(*coloring(adj))
