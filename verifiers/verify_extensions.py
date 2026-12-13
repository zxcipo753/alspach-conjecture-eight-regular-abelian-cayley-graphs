#!/usr/bin/env python3
"""Exact edge checks and finite cases for the eight-regular extensions and census through order 64. Python 3.8+."""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def require(ok, *msg):
    if not ok:
        raise ValueError(msg)


def edge(x, y):
    return (x, y) if x < y else (y, x)


def tour(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    require(all(len(a) == 2 for a in adj), "not two-regular")
    p, x = -1, 0
    vs = []
    while True:
        vs.append(x)
        a, b = adj[x]
        p, x = x, (a if a != p else b)
        if x == 0:
            return vs


def verify(n, expected, colors):
    expected = Counter(expected)
    require(
        len(expected) == n * len(colors)
        and all(a < b and v == 1 for (a, b), v in expected.items()),
        "not simple",
    )
    require(Counter(e for col in colors for e in col) == expected, "edge partition")
    for i, col in enumerate(colors):
        require(len(tour(n, col)) == n, "short cycle", i, n)


def trade(X, Y, o, p, q, r):
    X.remove(edge(o, p))
    Y.remove(edge(o, q))
    X.add(edge(o, q))
    Y.add(edge(o, p))
    X.remove(edge(q, r))
    Y.remove(edge(p, r))
    X.add(edge(p, r))
    Y.add(edge(q, r))


def cube_layers(l, k, u):
    # Label y*n+x represents x*b+y*a. 2a=4u*b.
    n = 4 * l
    h = 2 * n

    def a(z):
        return z + n if z < n else (z + 4 * u) % n

    def b(z, j=1):
        return z // n * n + (z + j) % n

    initial = [{edge(z, f(z)) for z in range(h)} for f in (a, b, lambda x: b(x, k))]

    def do(c, r, x, j):
        trade(c[0], c[r], x, a(x), b(x, j), a(b(x, j)))

    t0 = 3 if l == 2 else next(t for t in range(4, n, 4) if (t + k) % n != 1)
    low = [p.copy() for p in initial]
    high = [p.copy() for p in initial]
    trade(high[1], high[2], 0, 1, k, k + 1)
    for c in [low, high]:
        do(c, 1, 1, 1)
        do(c, 2, t0, k)
    do(high, 1, k + 1, 1)
    return initial, low, high, a, b


def path_reserves(h, high, last):
    paths = []
    for j, E in enumerate(high):
        seq = tour(h, E)
        require(len(seq) == h, "bad high layer")
        seq += seq[:2]
        paths.append(
            [
                seq[i : i + 3]
                for i in range(h)
                if last[j] not in (edge(*seq[i : i + 2]), edge(*seq[i + 1 : i + 3]))
            ]
        )

    def choose(i, blocked):
        if i == 3:
            return []
        for P in paths[i]:
            if blocked.isdisjoint(P):
                tail = choose(i + 1, blocked.union(P))
                if tail is not None:
                    return [P] + tail

    return choose(0, set())


def seven(l, k, u):
    n = 4 * l
    h = 2 * n
    initial, low, high, a, b = cube_layers(l, k, u)
    verify(h, (e for X in initial for e in X), high)
    if l >= 3:
        # (interface, colour, required starting sheet)
        layout = [
            (0, 1, 0),
            (0, 2, 6),
            (1, 1, 4),
            (1, 2, 1),
            (0, 0, 3),
            (0, 0, 1),
            (1, 0, 2),
        ]
        opts = []
        for i, j, s in layout:
            F = (low if i == 0 else high)[j] & high[j]
            opts.append(
                [
                    (i, j, edge(z, (a(z) if not j else b(z, 1 if j == 1 else k))))
                    for z in range(n * (s // 4) + s % 4, n * (1 + s // 4), 4)
                    if edge(z, (a(z) if not j else b(z, 1 if j == 1 else k))) in F
                ]
            )
    else:
        opts = [
            [(i, j, e) for e in sorted((low if i == 0 else high)[j] & high[j])]
            for i, j in [(0, 0), (0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]
        ]
    short = set(tour(h, low[0]))

    def sheet(z):
        return z // n * 4 + z % 4

    def gen(chosen, V):
        if len(chosen) == 7:
            require(len(set(V)) == 1, "no tree")
            P = path_reserves(h, high, {j: e for i, j, e in chosen if i == 1})
            if P:
                return chosen, P
            return
        for i, j, e in opts[len(chosen)]:
            x, y = e
            if any(
                (r == i and (x in f or y in f))
                or (j == s and e == f)
                or (j == s == 0 and r == i == 0 and ((x in short) == (f[0] in short)))
                for r, s, f in chosen
            ):
                continue
            c, d = V[sheet(x)], V[sheet(y)]
            if c == d:
                continue
            answer = gen(chosen + [(i, j, e)], [c if z == d else z for z in V])
            if answer:
                return answer

    pair = gen([], list(range(8)))
    require(pair, "no seven", l, k, u)
    return initial, low, high, *pair


def cube(l, k, u, v, m):
    initial, low, high, joins, P = seven(l, k, u)
    n = 4 * l
    h = 2 * n
    size = m * h
    D = [
        edge(z, z + h if z + h < size else z % h // n * n + (z + 4 * v) % n)
        for z in range(size)
    ]
    raw = D + [
        edge(i * h + x, i * h + y) for i in range(m) for col in initial for x, y in col
    ]
    F = [
        {
            edge(i * h + x, i * h + y)
            for i in range(m)
            for x, y in (low if i == 0 else high)[j]
        }
        for j in range(3)
    ]
    F.append(set(D))

    def sw(i, j, x, y):
        x += i * h
        y += i * h
        trade(F[j], F[3], x, y, x + h, y + h)

    for i, j, (x, y) in joins:
        sw(i, j, x, y)
    require(len(tour(size, F[3])) == size, "vertical tree")
    if m > 3:
        for j, path in enumerate(P):
            for flip in range(2):
                for i in range(2, m - 1):
                    r = (i + flip) % 2
                    sw(i, j, path[r], path[r + 1])
                if len(tour(size, F[3])) == size:
                    break
                for i in range(2, m - 1):
                    r = (i + flip) % 2
                    x, y = path[r] + i * h, path[r + 1] + i * h
                    trade(F[3], F[j], x, y, x + h, y + h)
    verify(size, raw, F)


def group(M):
    """Addition table, negative and inverse pairs in lexicographic coordinates."""
    V = list(product(*(range(m) for m in M)))
    code = {z: i for i, z in enumerate(V)}
    T = [[code[tuple((a + b) % m for a, b, m in zip(x, y, M))] for y in V] for x in V]
    neg = [row.index(0) for row in T]
    return T, neg


def subgroup(T, S):
    seen = {0}
    q = [0]
    for x in q:
        for s in S:
            y = T[x][s]
            if y not in seen:
                seen.add(y)
                q.append(y)
    return seen


def natural(T, neg, S):
    n = len(T)
    cols = [{edge(x, T[x][a]) for x in range(n)} for a in S if neg[a] != a]
    I = [a for a in S if neg[a] == a]
    require(len(I) % 2 == 0)
    for u, v in zip(I[::2], I[1::2]):
        cols.append({edge(x, T[x][a]) for x in range(n) for a in (u, v)})
    return cols


def components(n, F):
    seen = [False] * n
    s = 0
    for i in range(n):
        if seen[i]:
            continue
        s += 1
        x = i
        while True:
            seen[x] = True
            a, b = F[x]
            if not seen[a]:
                x = a
            elif not seen[b]:
                x = b
            else:
                break
    return s


def solve(n, cols, seed=0):
    """Search only. Every accepted edge partition is checked separately."""
    from random import Random

    rng = Random(seed)
    Fs = []
    for col in cols:
        F = [[] for _ in range(n)]
        for u, v in sorted(col):
            F[u].append(v)
            F[v].append(u)
        Fs.append(F)
    cost = [components(n, F) for F in Fs]
    k = len(cols)
    for trial in range(10000):
        if max(cost) == 1:
            ans = [{(u, v) for u in range(n) for v in F[u] if u < v} for F in Fs]
            verify(n, [e for X in cols for e in X], ans)
            return ans
        i = rng.choice([i for i, v in enumerate(cost) if v > 1])
        j = (i + rng.randrange(1, k)) % k
        P, Q = Fs[i], Fs[j]
        v = rng.randrange(n)
        # A first repeated state on an alternating trail supplies a closed trade.
        used = {}
        hist = []
        while (v, len(hist) & 1) not in used:
            b = len(hist) & 1
            used[v, b] = len(hist)
            F = (P, Q)[b]
            a, c = F[v]
            if rng.getrandbits(1):
                a, c = c, a
            if (a, b) in used and hist[used[a, b]][1] == v:
                a = c
            hist.append((v, a))
            v = a
        r = used[v, len(hist) & 1]
        # Check the trail explicitly, including edges traversed backwards.
        if len({edge(*e) for e in hist[r:]}) != len(hist) - r:
            continue
        if r % 2:
            hist = hist[r + 1 :] + hist[r : r + 1]
        else:
            hist = hist[r:]
        for u, v in hist[::2]:
            P[u].remove(v)
            P[v].remove(u)
        for u, v in hist[1::2]:
            Q[u].remove(v)
            Q[v].remove(u)
        for u, v in hist[::2]:
            Q[u].append(v)
            Q[v].append(u)
        for u, v in hist[1::2]:
            P[u].append(v)
            P[v].append(u)
        x, y = components(n, P), components(n, Q)
        if x + y <= cost[i] + cost[j] or trial % 97 == 96:
            cost[i], cost[j] = x, y
        else:
            for u, v in hist[::2]:
                Q[u].remove(v)
                Q[v].remove(u)
            for u, v in hist[1::2]:
                P[u].remove(v)
                P[v].remove(u)
            for u, v in hist[::2]:
                P[u].append(v)
                P[v].append(u)
            for u, v in hist[1::2]:
                Q[u].append(v)
                Q[v].append(u)
    raise ValueError(("no certificate", n, seed))


def factors(n, base=1):
    for j in range(max(2, base), n + 1, 1):
        if j % base == 0 and n % j == 0:
            if n == j:
                yield (j,)
            else:
                for tail in factors(n // j, j):
                    yield (j,) + tail


def generators(M, T, neg):
    """Some explicit automorphisms. No completeness assumption is needed."""
    V = list(product(*(range(m) for m in M)))
    idx = {z: i for i, z in enumerate(V)}
    perms = set()
    for i, m in enumerate(M):
        for j, r in enumerate(M):
            for c in range(2, m) if i == j else (m // gcd(m, r),):
                if i == j and gcd(c, m) != 1:
                    continue
                if i != j and c == m:
                    continue
                P = tuple(
                    idx[
                        x[:i] + (((0 if i == j else x[i]) + c * x[j]) % m,) + x[i + 1 :]
                    ]
                    for x in V
                )
                require(len(set(P)) == len(V))
                perms.add(tuple(min(p, neg[p]) for p in P))
    return sorted(perms)


def orbits(M, T, neg):
    """Exhaust all labelled choices, reducing by explicit relabellings."""
    O = [i for i in range(1, len(T)) if i < neg[i]]
    I = [i for i in range(1, len(T)) if i == neg[i]]
    perms = generators(M, T, neg)
    for r in range(5):
        seen = set()
        for x in combinations(O, r):
            for y in combinations(I, 8 - 2 * r):
                S = tuple(sorted(x + y))
                if S in seen:
                    continue
                seen.add(S)
                q = [S]
                for B in q:
                    for P in perms:
                        z = tuple(sorted(P[u] for u in B))
                        if z not in seen:
                            seen.add(z)
                            q.append(z)
                if len(subgroup(T, S)) == len(T):
                    yield S, len(q)


def binary(r):
    # Fix a basis, then identify all changes of the marked basis.
    n = 2**r
    axes = tuple(1 << j for j in range(r))
    pool = [x for x in range(1, n) if x not in axes]
    seen = set()
    for extra in combinations(pool, 8 - r):
        if extra in seen:
            continue
        seen.add(extra)
        q = [extra]
        for E in q:

            def push(B, q=q):
                B = tuple(sorted(B))
                if B not in seen:
                    seen.add(B)
                    q.append(B)

            for i, a in enumerate(axes[:-1]):
                b = axes[i + 1]
                push(x ^ ((a ^ b) if bool(x & a) != bool(x & b) else 0) for x in E)
            for x in E:
                for a in axes:
                    if x & a:
                        push(x if z == x else z ^ ((x ^ a) if z & a else 0) for z in E)
        yield tuple(sorted(axes + extra)), len(q)


def count_generating_sets(T, neg):
    """Independent count by exact spans in the subgroup lattice."""
    from math import comb

    n = len(T)
    cyclic = [subgroup(T, [x]) for x in range(n)]
    Q = [frozenset((0,))]
    seen = set(Q)
    for X in Q:
        for x in range(1, n):
            if x in X:
                continue
            H = frozenset(T[i][j] for i in X for j in cyclic[x])
            if H not in seen:
                seen.add(H)
                Q.append(H)
    counts = {}
    for X in sorted(Q, key=len):
        i = sum(neg[a] == a for a in X) - 1
        raw = sum(comb((len(X) - 1 - i) // 2, k) * comb(i, 8 - 2 * k) for k in range(5))
        counts[X] = raw - sum(v for H, v in counts.items() if H < X)
    return counts[frozenset(range(n))]


def census(limit, verbose=False):
    groups = count = total = target = collisions = 0
    for n in list(range(9, limit + 1)) + [x for x in (64, 128, 256) if x > limit]:
        for M in factors(n):
            elementary = M[-1] == 2
            if n > limit and not elementary:
                continue
            groups += 1
            T, neg = group(M)
            d = 0
            before = total
            for S, card in binary(len(M)) if elementary else orbits(M, T, neg):
                d += 1
                count += 1
                if not elementary:
                    total += card
                if n % 2 == 0 and all(neg[x] != x for x in S):
                    H = [subgroup(T, [x]) for x in S]
                    if max(map(len, H)) < n and any(n // len(B) % 2 == 0 for B in H):
                        target += 1
                        for i, B in enumerate(H):
                            if any(x in B for j, x in enumerate(S) if j != i):
                                continue
                            if any(T[x][x] in B for j, x in enumerate(S) if i != j):
                                continue
                            if any(
                                T[x][y] in B or T[x][neg[y]] in B
                                for x, y in combinations(
                                    [x for j, x in enumerate(S) if i != j], 2
                                )
                            ):
                                collisions += 1
                try:
                    solve(n, natural(T, neg, S))
                except ValueError:
                    print("retry", M, S, flush=True)
                    solve(n, natural(T, neg, S), 1)
            if not elementary:
                require(
                    total - before == count_generating_sets(T, neg), "labelled count", M
                )
            if verbose:
                print(M, d, flush=True)
    print(
        "census",
        limit,
        "groups",
        groups,
        "representatives",
        count,
        "nonbinary labelled",
        total,
        "target representatives",
        target,
        "repeated ordinary rooted projections",
        collisions,
    )


def unit_seed(w, T):
    # Label the seam +1. Switch on a pair of matchings with a spanning
    # alternating path on their support. The two ends are isolated ports.
    m = len(T)
    D = {edge(x, x + w if x < 2 * w else (x + 1) % w) for x in range(3 * w)}

    def go(P, left, right):
        if not left and not right:
            F = D.copy()
            for j, x in enumerate(P[:-1]):
                y = P[j + 1]
                u = x + w * (j % 2)
                v = y + w * (j % 2)
                F.remove(edge(u, u + w))
                F.remove(edge(v, v + w))
                F.add(edge(u, v))
                F.add(edge(u + w, v + w))
            return len(tour(3 * w, F)) == 3 * w
        for i in sorted(left):
            for sign in (1, -1):
                z = (P[-1] + sign * T[i]) % w
                if z not in P and go(P + [z], right, left - {i}):
                    return True
        return False

    return go([0], set(range(m)), set(range(m)))


def ring(w, n, mu):
    # Vertex iw+x. The positive step at the last column goes up by mu.
    h = w * n

    def v(i, x):
        return i * w + x % w

    def forward(i, x):
        return v((i + 1) % n, x + (mu if i + 1 == n else 0))

    V = {edge(v(i, x), v(i, x + 1)) for i in range(n) for x in range(w)}
    R = {edge(v(i, x), forward(i, x)) for i in range(n) for x in range(w)}
    raw = V | R

    def sw(i, x):
        trade(V, R, v(i, x), v(i, x + 1), forward(i, x), forward(i, x + 1))

    t = gcd(w, mu)
    if t % 2 == 0 and n % 2 == 0:
        for x in range(w):
            e = edge(v(n - 1, x), forward(n - 1, x))
            R.remove(e)
            V.add(e)
            j = 0 if x % 2 == 0 else n - 1
            e = edge(v(j, x), v(j, x + 1))
            V.remove(e)
            R.add(e)
        for i in range(n - 2):
            sw(i, 1 + i % 2)
    elif t % 2 == 0:
        for x in range(t - 2):
            sw(x % 2, x)
        p = t - 2
        for i in range(2 if t > 2 else 0, n):
            sw(i, p - i % 2)
    else:
        for x in range(t - 1):
            sw(x % 2, x)
        start = 2 if t > 1 else 0
        p = t - 1
        if n % 2 and t > 1:
            p = t - 2
        if n % 2 == 0:
            sw(start, p)
            start += 1
        for i in range(start, n - 1):
            sw(i, p - 1 + (i - start) % 2)
        # For t=1 and odd n the initial side of the first pair can matter.
        if len(tour(h, R)) != h and t == 1 and n % 2:
            for i in range(n - 1):
                x = -1 + i % 2
                trade(R, V, v(i, x), v(i, x + 1), forward(i, x), forward(i, x + 1))
            for i in range(n - 1):
                sw(i, -(i % 2))
    verify(h, raw, [V, R])
    return V, R


def ring_tests():
    count = 0
    for w in range(3, 31):
        for n in range(3, 13):
            for mu in range(w):
                _, R = ring(w, n, mu)
                bits = [
                    [int(edge(i * w + x, i * w + (x + 1) % w) in R) for x in range(w)]
                    for i in range(n)
                ]
                require(all(0 < sum(a) < w for a in bits), "monochromatic")
                if w % 2 == 0:
                    b = [[sum(a[p::2]) for p in (0, 1)] for a in bits]
                    if w == 4:
                        require(any(1 in a for a in b), "mixed")
                        require(
                            any(
                                (min(b[i]) == 0 or max(b[i]) == 2) and b[j] == [1, 1]
                                for i in range(n)
                                for j in ((i + 1) % n, (i - 1) % n)
                            ),
                            n,
                            mu,
                            b,
                        )
                    else:
                        require(
                            any(0 < x and 2 * x < w // 2 for a in b for x in a),
                            "sparse",
                            w,
                            n,
                            mu,
                            b,
                        )
                count += 1
    print("rotation rings", count)


def prism(r, lam, eps, sheets):
    # x,c,d are numbered 0,1,2. Labels 2*r*j+i (plus 4*r*k in x+B).
    f = 2 * r
    h = 4 * f
    t = lambda z, i: z // f * f + (z + i) % f
    x = lambda z: z + 2 * f if z < 2 * f else t(z - 2 * f, 1)
    c = lambda z: z + f if z // f % 2 == 0 else t(z - f, lam)
    d = lambda z: t(c(z), eps - lam)
    require(gcd(2 * eps - lam, f) == gcd(lam, f) == 2)
    require(3 <= eps <= f - 3)
    U = eps + 1
    V = f + 2
    R = [x, c, d]
    initial = [{edge(z, g(z)) for z in range(h)} for g in R]
    C = [E.copy() for E in initial]
    for u in (0, x(f)):
        trade(C[1], C[2], u, c(u), d(u), d(c(u)))
    trade(C[1], C[0], U, c(U), x(U), x(c(U)))
    low = [E.copy() for E in C]
    trade(C[2], C[0], V, d(V), x(V), x(d(V)))
    trade(C[1], C[0], f, d(f), x(f), x(d(f)))
    verify(h, [e for E in initial for e in E], C)
    require(
        len(tour(h, low[0])) == len(tour(h, low[1])) == h
        and len(tour(h, low[2])) == h // 2
    )

    def pt(z):
        return 4 * (z // (2 * f)) + ((z // f % 2) ^ (z % 2)) + 2 * (z % 2)

    def q(z):
        return pt(z) if sheets == 8 else pt(z) // 2

    if sheets == 8:
        # coordinate blocks are 0,c,d,c+d
        layout = [
            (0, 2, 0, 2),
            (0, 2, 4, 6),
            (0, 1, 0, 1),
            (1, 2, 1, 3),
            (1, 1, 4, 5),
            (0, 0, 3, 7),
            (1, 0, 0, 4),
        ]
    else:
        low = C
        layout = [
            (0, 0, 2, 2),
            (0, 2, 1, 1),
            (0, 1, 3, 3),
            (1, 1, 0, 2),
            (1, 2, 0, 1),
            (1, 0, 1, 3),
        ]

    def solve_ports(L):
        if len(L) == len(layout):
            P = path_reserves(h, C, {j: e for i, j, e in L if i == 1})
            return (L, P) if P else None
        i, j, p, b = layout[len(L)]
        for z, e in enumerate(sorted(low[j] & C[j] if i == 0 else C[j])):
            a, g = e
            if {q(a), q(g)} != {p, b}:
                continue
            if any(
                (s == i and set(e) & set(v)) or (j == k and v == e) for s, k, v in L
            ):
                continue
            ans = solve_ports(L + [(i, j, e)])
            if ans:
                return ans

    plan = solve_ports([])
    require(plan, "ports", r, lam, eps, sheets)
    L, P = plan
    D = {
        edge(z, z + h if z < 2 * h else (t(z % h, 2) if sheets == 8 else c(z % h)))
        for z in range(3 * h)
    }
    F = [
        {
            edge(i * h + a, i * h + b)
            for i in range(3)
            for a, b in (low if i == 0 else C)[j]
        }
        for j in range(3)
    ]
    original = [
        edge(i * h + a, i * h + b) for i in range(3) for E in initial for a, b in E
    ] + list(D)
    for i, j, (a, b) in L:
        a += i * h
        b += i * h
        trade(F[j], D, a, b, a + h, b + h)
    verify(3 * h, original, F + [D])
    return L, P


def nested_three():
    # B=<c>=C_(2r), d even of index two, 3a=mu*c, b=a+j*c.
    count = 0
    for r in range(3, 9):
        h = 2 * r
        n = 3 * h
        for q in range(1, 1 + r // 2):
            if gcd(q, r) != 1:
                continue
            for mu in range(0, h, 2):
                for j in range(2, h, 2):
                    cols = []
                    for a, b in ((1, 0), (2 * q, 0), (0, 1), (j, 1)):
                        cols.append(
                            {
                                edge(
                                    i * h + z,
                                    ((i + b) % 3) * h
                                    + (z + a + mu * ((i + b) // 3)) % h,
                                )
                                for z in range(h)
                                for i in range(3)
                            }
                        )
                    solve(n, cols)
                    count += 1
    print("index-three small nested presentations", count)


def product_mark(w, T):
    # Interfaces 0 and 1 alternate along the path. At a given colour
    # the used interfaces must alternate in that colour's cyclic order.
    inv = [pow(a, -1, w) for a in T]

    def dfs(v, used, C):
        if len(used) == w:
            return (
                []
                if all(
                    R
                    and all(
                        a[1] != b[1]
                        for a, b in zip(sorted(R), sorted(R)[1:] + sorted(R)[:1])
                    )
                    for R in C
                )
                else None
            )
        if sum(2 if not R else len(R) % 2 for R in C) > w - len(used):
            return
        for i, a in enumerate(T):
            for d in (a, -a):
                if d < 0 and len(used) == 1:
                    continue
                z = (v + d) % w
                if z in used:
                    continue
                p = v if d > 0 else z
                key = p * inv[i] % w
                C[i].append((key, (len(used) - 1) % 2))
                s = dfs(z, used | {z}, C)
                if s is not None:
                    return [(i, v, z)] + s
                C[i].pop()

    path = dfs(0, {0}, [[] for _ in T])
    require(path, w, T)
    cols = [
        {edge(w * i + x, w * i + (x + a) % w) for x in range(w) for i in range(3)}
        for a in T
    ]
    D = {edge(x, (x + w) % (3 * w)) for x in range(3 * w)}
    raw = list(D) + [e for C in cols for e in C]
    for r, (i, x, y) in enumerate(path):
        x += w * (r % 2)
        y += w * (r % 2)
        trade(cols[i], D, x, y, x + w, y + w)
    verify(3 * w, raw, cols + [D])
    # Connectivity of the subpaths through layer one.
    for E in cols + [D]:
        seq = tour(3 * w, E)
        # A run inside layer 1 must have neighbours in different layers.
        for a in range(3 * w):
            if seq[a] // w == 1 or seq[(a + 1) % (3 * w)] // w != 1:
                continue
            j = a + 2
            while seq[j % (3 * w)] // w == 1:
                j += 1
            require(seq[a] // w != seq[j % (3 * w)] // w, "nontransverse")
    return path


def small_stacks():
    from itertools import combinations_with_replacement

    def paths(T, U, w):
        if not T:
            return True
        for i in range(w):
            P = {(i + a * T[0]) % w for a in range(3)}
            if P.isdisjoint(U) and paths(T[1:], U | P, w):
                return True
        return False

    counts = Counter()
    for w in (11, 13, 17, 19, 23):
        for s in (3, 4):
            if w > 9 * (s - 1):
                continue
            choices = combinations_with_replacement if s == 3 else combinations
            for T in choices(range(1, w // 2 + 1), s):
                if paths(T, set(), w):
                    counts["disjoint"] += 1
                else:
                    require(unit_seed(w, T), "unit seed", w, T)
                    counts["alternating"] += 1
        if w < 21:
            for T in combinations(range(2, w // 2 + 1), 3):
                product_mark(w, (1,) + T)
                counts["product"] += 1
    print("small stacks", dict(counts))


def cap_schedule(n, chords, bits):
    terminals = set(sum(chords, ()))
    for seam in range(n):
        if seam in terminals or (seam + 1) % n in terminals:
            continue
        path = [(seam + j) % n for j in range(1, n)]
        for omit in combinations(path, 3):
            use = [i for i in path if i not in omit]
            # Contract the three pairs and retain a spanning tree.
            comp = list(range(n))
            for i, j in list(chords) + [(i, (i + 1) % n) for i in [seam] + use]:
                a, b = comp[i], comp[j]
                if a == b:
                    break
                comp = [a if c == b else c for c in comp]
            else:
                for wd in words(len(use)):
                    F = {}
                    for i, s in zip(use, wd):
                        for j in (i, (i + 1) % n):
                            if j in terminals:
                                if j in F and F[j] != s:
                                    break
                                F[j] = s
                        else:
                            continue
                        break
                    else:
                        if all(
                            x not in F or y not in F or F[x] * F[y] == b
                            for (x, y), b in zip(chords, bits)
                        ):
                            return seam, use, wd


@lru_cache(None)
def words(n, h=0):
    if n == 0:
        return ((),) if h == 0 else ()
    return tuple(
        (i,) + z
        for i in (1, -1)
        if 0 <= h + i <= min(n - 1, 2)
        for z in words(n - 1, h + i)
    )


def cap_tests():
    # Fix one endpoint at zero, with no dihedral or sign reductions.
    num = 0
    for n in (8, 10, 12, 14, 16):
        for a, b, c in combinations(range(1, n), 3):
            for x in (a, b, c):
                chords = ((0, x), tuple(i for i in (a, b, c) if i != x))
                if any((u - v) % n in (1, n - 1) for u in chords[0] for v in chords[1]):
                    continue
                if not any((u - v) % 2 for u, v in chords):
                    continue
                if n == 8 and not all((u - v) % n in (1, n - 1) for u, v in chords):
                    continue
                for bits in product((1, -1), repeat=2):
                    require(cap_schedule(n, chords, bits), "schedule", n, chords, bits)
                    num += 1
    P = [[int(x) for x in s] for s in ("01234567", "01254763", "03274165")]
    Q = Counter(
        edge(i, (i + 1) % 4 + 4 * ((i // 4) ^ j)) for i in range(8) for j in (0, 0, 1)
    )
    cols = [{edge(R[i], R[i - 1]) for i in range(8)} for R in P]
    require(all(sorted(R) == list(range(8)) for R in P))
    require(Counter(e for F in cols for e in F) == Q)
    require(
        any(
            (i, i + 1) in cols[1]
            and edge(j, (j + 1) % 8) in cols[2]
            and (j - i) % 8 in (3, 4, 5)
            for i in range(7)
            for j in range(8)
        )
    )
    require(num == 4592)
    print("cap layouts with bits", num, "and doubled plane marking")


def exceptional_tests():
    num = tot = 0
    for l in range(2, 15):
        units = tuple(x for x in range(1, l) if gcd(x, l) == 1)
        for k in range(5, 4 * l, 4):
            if gcd(k, l) > 1:
                continue
            for u in units:
                for m in (3, 5, 9):
                    cube(l, k, u, units[(u + m) % len(units)], m)
                    num += 1
    for r in range(3, 16, 2):
        for lam, ep in product(range(2, 2 * r, 2), range(3, 2 * r - 2, 2)):
            if gcd(lam, 2 * r) != 2 or gcd(2 * ep - lam, 2 * r) != 2:
                continue
            for s in (4, 8):
                prism(r, lam, ep, s)
                tot += 1
    print("negative quotients", num, "cube lifts and", tot, "prism templates")


def medium():
    # The elementary binary case is already in census. The one additional
    # type with at least 31 involutions is covered by c4_binary.
    groups = num = total = target = tlabel = 0
    ordinary = olab = 0
    for n in range(33, 65):
        for M in factors(n):
            if M[-1] == 2 or M == (2, 2, 2, 2, 4):
                continue
            groups += 1
            T, neg = group(M)
            before = total
            for S, card in orbits(M, T, neg):
                solve(n, natural(T, neg, S))
                num += 1
                total += card
                if len(S) == 4:
                    if n == 64:
                        ordinary += 1
                        olab += card
                    if n % 2 == 0:
                        sizes = [len(subgroup(T, [x])) for x in S]
                        if n not in sizes and any(n // z % 2 == 0 for z in sizes):
                            target += 1
                            tlabel += card
            require(
                total - before == count_generating_sets(T, neg), "labelled count", M
            )
    require(ordinary == 3378 and olab == 158716)
    print(
        "additional groups",
        groups,
        "through order 64 representatives",
        num,
        "labelled",
        total,
        "target representatives",
        target,
        "target labelled",
        tlabel,
    )
    print("order 64 ordinary representatives", ordinary, "labelled", olab)


def ports(F, q, r):
    n = q * r
    H = sorted(F[0]), sorted(F[1]), sorted(F[2])

    # one matching independent per interface
    def acceptable(l):
        links = [(a // r, b // r) for a, b in l]
        if q == 4:
            vs = {0}
            for _ in links:
                for x, y in links:
                    if x in vs or y in vs:
                        vs.update((x, y))
            return len(vs) == 4
        if {x for x, y in links if x == y} == {0, 1} and any(x != y for x, y in links):
            return True
        if all(x != y for x, y in links):
            (a, b), (c, d), (e, f) = l
            return ((c - a) % r < (e - a) % r) != ((d - b) % r < (f - b) % r)
        return False

    def ready(A, B):
        if set(A) & set(B):
            return False
        D = {x: [] for T in (A, B) for E in T for x in E}
        for E in A + B:
            a, b = E
            D[a].append(b)
            D[b].append(a)
        while D:
            x = next(iter(D))
            comp = {x}
            Q = [x]
            for a in Q:
                for b in D[a]:
                    if b not in comp:
                        Q.append(b)
                        comp.add(b)
            if len(Q) % 2 == 0 or all(len(D[a]) == 2 for a in Q):
                return False
            for a in Q:
                del D[a]
        return True

    def match(H):
        for a in H[0]:
            for b in H[1]:
                if set(a) & set(b):
                    continue
                U = set(a + b)
                for c in H[2]:
                    if U.isdisjoint(c):
                        yield (a, b, c)

    for l in match(H):
        if not acceptable(l):
            continue
        if n >= 21:
            if path_reserves(n, F, dict(enumerate(l))):
                return l, None
        else:
            for b in match(H):
                if ready(l, b):
                    return l, b
    return None


def small_sheets():
    cases = [
        (q, r, b)
        for q in (2, 4)
        for r in range(8 // q, 13)
        for b in range(1 + (q == 4))
    ]
    total = 0
    for q, r, plane in cases:
        n = q * r
        num = 0
        for s in range(gcd(r, 2 if plane else q)):
            if plane:
                T = [
                    [
                        ((x // r) ^ (y // r)) * r
                        + (x % r + y % r + s * ((x // r) & (y // r) & 1)) % r
                        for x in range(n)
                    ]
                    for y in range(n)
                ]
            else:
                T = [
                    [
                        ((x // r + y // r) % q) * r
                        + (x % r + y % r + s * ((x // r + y // r) // q)) % r
                        for x in range(n)
                    ]
                    for y in range(n)
                ]
            neg = [row.index(0) for row in T]
            for S in combinations([x for x in range(n) if x < neg[x]], 3):
                if len(subgroup(T, S)) < n:
                    continue
                num += 1
                for seed in range(10):
                    F = solve(n, natural(T, neg, S), seed)
                    plan = ports(F, q, r)
                    if plan:
                        L, R = plan
                        # Use the actual generator 1 of U at the seam.
                        # For small layers also trace the first repeated junction.
                        for m in (2, 4) if R is not None else (2,):
                            D = {
                                edge(
                                    a,
                                    a + n
                                    if a + n < n * m
                                    else (a % n) // r * r + (a + 1) % r,
                                )
                                for a in range(m * n)
                            }
                            cols = [
                                {
                                    edge(z * n + a, z * n + b)
                                    for a, b in E
                                    for z in range(m)
                                }
                                for E in F
                            ]
                            raw = list(D) + [e for E in cols for e in E]
                            for i in range(m - 1):
                                for j, (a, b) in enumerate(L if i % 2 == 0 else R):
                                    a += i * n
                                    b += i * n
                                    trade(cols[j], D, a, b, a + n, b + n)
                            verify(n * m, raw, cols + [D])
                        break
                else:
                    raise ValueError(("missing two/four-sheet certificate", q, r, s, S))
        total += num
        print("sheet cases", "plane" if plane else "cyclic", q, r, num)
    require(total == 15783)
    print("total small sheets", total)


def cyclic_eight():
    records = [
        ("111", "01234567", "01234567", "01234567", "01", "23"),
        ("112", "01234567", "01234576", "02465317", "01", "24"),
        ("113", "01234567", "01234567", "03614725", "01", "25"),
        ("122", "01243576", "02317546", "02465317", "02", "13"),
        ("123", "01234567", "02417536", "03164725", "02", "13"),
    ]
    for S, P, Q, R, a, b in records:
        E = Counter(edge(i, (i + int(s)) % 8) for s in S for i in range(8))
        U = [tuple(map(int, T)) for T in (P, Q, R)]
        require(all(sorted(T) == list(range(8)) for T in U))
        E1, E2, E3 = [{edge(T[i - 1], T[i]) for i in range(8)} for T in U]
        require(E == Counter(list(E1) + list(E2) + list(E3)))
        require(
            tuple(map(int, a)) in E2
            and tuple(map(int, b)) in E3
            and set(a).isdisjoint(b)
        )
        C = tuple(tuple(P.index(x) for x in pair) for pair in (a, b))
        for bits in product((1, -1), repeat=2):
            require(cap_schedule(8, C, bits), S, bits)
    print("cyclic octets", len(records))


def block_switch(V, w, i, start, j, other):
    # In the c ring give the two c edges to the other ring and take
    # the d edges between their respective starts and ends.
    a, b = i * w + start, i * w + (start + 1) % w
    c, d = j * w + other, j * w + (other + 1) % w
    V.remove(edge(a, b))
    V.remove(edge(c, d))
    V.update((edge(a, c), edge(b, d)))


def nested_tests():
    num = 0
    for w, n in product(range(6, 17, 2), range(4, 10)):
        I = (3, 4) if n % 2 else (1, n - 2)
        for mu in range(0, w, 2):
            C, _ = ring(w, n, mu)
            for d in range(2, w // 2 + 1, 2):
                if gcd(d, w) > 2:
                    continue
                choices = []
                for j in I:
                    choices.append(
                        [
                            x
                            for x in range(w)
                            if all(
                                edge(j * w + p % w, j * w + (p + 1) % w) in C
                                for p in (x, x + d)
                            )
                        ]
                    )
                for x, y in product(*choices):
                    V = C.copy()
                    for j, z in zip(I, (x, y)):
                        block_switch(V, w, j, z, j, (z + d) % w)
                    require(
                        len(tour(n * w, V)) == n * w, "nested joins", w, n, mu, d, x, y
                    )
                    num += 1
    print("nested absorption traces", num)


def chord_tests():
    num = 0
    for n, w in product((3, 4, 5, 6, 7), (4, 6)):
        m = 2 * n
        end = m - 1
        if n == 3:
            chord = (0, 1)
            use = [1, 2]
        elif n == 4:
            chord = (1, 2)
            use = [0, 1, 2, 3]
        else:
            chord = (1, 3)
            use = [i for i in range(m - 1) if i not in (1, 3, m - 2)]

        def plan(B, n=n, w=w, use=use):
            for cap in (0, 1):
                if 0 in B and B[0] % 2 == cap:
                    continue
                seq = []
                for i, j in zip(use[::2], use[1::2]):
                    for p in range(1 - cap, w, 2):
                        if p in (B.get(i), B.get(i + 1)):
                            continue
                        options = range(cap, w, 2) if w == 4 else [(p + 1) % w]
                        q = next(
                            (z for z in options if z not in (B.get(j), B.get(j + 1))),
                            None,
                        )
                        if q is not None:
                            seq.extend((p, q))
                            break
                    else:
                        break
                if len(seq) == len(use):
                    return cap, seq
            raise ValueError(("no two-chord plan", n, w, B))

        def vert(i, p, w=w):
            return edge(i * w + p % w, i * w + (p + 1) % w)

        def path(i, p, w=w):
            return edge(i * w + p, (i + 1) * w + p)

        H = {vert(i, p) for i in range(m) for p in range(w)}
        G = {path(i, p) for i in range(end) for p in range(w)}
        for idx, T in enumerate(product(range(w), repeat=4)):
            B = dict(zip(chord + tuple(x + n for x in chord), T))
            cap, seq = plan(B)
            mu = 2 * (idx % (w // 2))
            S = {edge(end * w + i, (i + mu) % w) for i in range(w)}
            D = {vert(0 if i % 2 == cap else end, i) for i in range(w)}
            V = H - D | S
            R = G | D
            for i in chord:
                block_switch(V, w, i, B[i], i + n, B[i + n])
            for i, p in zip(use, seq):
                q = (p + 1) % w
                trade(V, R, i * w + p, i * w + q, (i + 1) * w + p, (i + 1) * w + q)
            require(
                len(tour(m * w, V)) == len(tour(m * w, R)) == m * w,
                "chord traces",
                n,
                w,
                T,
            )
            num += 1
    print("antipodal absorption traces", num)


def c4_binary():
    # A basis of the projected marks can be chosen after fixing (1,0).
    # First list the ordinary basis entries, then the involutory ones.
    num = 0
    for r in range(4, 7):
        w = 2**r
        T, neg = group((4,) + (2,) * r)
        for a in range(1, 5):
            for b in range(min(a - 1, r) + 1):
                e = 8 - 2 * a
                if e < r - b:
                    continue
                base = (
                    [w]
                    + [w + (1 << j) for j in range(b)]
                    + [1 << j for j in range(b, r)]
                )
                ordinary = [x for x in range(w, 2 * w) if x not in base]
                invol = [x for x in range(1, 4 * w) if neg[x] == x and x not in base]
                for O in combinations(ordinary, a - 1 - b):
                    for I in combinations(invol, e - (r - b)):
                        S = tuple(base) + O + I
                        require(len(subgroup(T, S)) == 4 * w)
                        solve(4 * w, natural(T, neg, S))
                        num += 1
    print("additional C4 times elementary binary presentations", num)


def bundle_example(w, n, counts, seed, coincident=False):
    """Trace labelled edges of the even-root construction with independent frames."""
    from random import Random

    rng = Random(seed)
    require(counts[0] % 2 == 0 and all(w % t == 0 for t in counts))
    m = len(counts)
    orders = [list(range(n)) for _ in counts]
    if not coincident:
        for order in orders[1:]:
            rng.shuffle(order)
    frames = [[0] * n] + [[rng.randrange(w) for _ in range(n)] for k in range(1, m)]
    if coincident:
        frames = [[0] * n for _ in counts]

    def vertex(i, h):
        return i * w + h % w

    def v(i, h):
        return (0, *edge(vertex(i, h), vertex(i, h + 1)))

    def ends(k, i, h):
        j = (i + 1) % n
        return vertex(orders[k][i], h + frames[k][i]), vertex(
            orders[k][j], h + frames[k][j] + (counts[k] if not j else 0)
        )

    def e(k, i, h):
        return (k + 1, *edge(*ends(k, i, h)))

    V = {v(i, h) for i in range(n) for h in range(w)}
    E = [{e(k, i, h) for i in range(n) for h in range(w)} for k in range(m)]
    raw = Counter(z for G in [V] + E for z in G)

    def full(G):
        return len(tour(w * n, [(a, b) for _, a, b in G])) == w * n

    def sw(k, i, h, back=False):
        x, y = ends(k, i, h)
        X, Y = (E[k], V) if back else (V, E[k])
        for a in (x, y):
            z = v(*divmod(a, w))
            X.remove(z)
            Y.add(z)
        for j in (h, h + 1):
            z = e(k, i, j)
            Y.remove(z)
            X.add(z)

    # Reserve the adjacent heights on all three columns of every even strip.
    pieces = []
    individual = []
    for k in range(1, m):
        t = counts[k]
        length = 0 if w < 10 else (t - 1) // 2 * 2
        size = 2 * (w // 8)
        if length:
            for a in range(0, length, size):
                pieces.append((k, a, min(length, a + size)))
        individual.extend((k, h) for h in range(length, t - 1))
    if n % 2 and len(individual) % 2 == 0:
        j = next((k for k in range(1, m) if counts[k] % 2), None)
        if j is not None:
            individual.append((j, counts[j] - 1))
    blocked = [set() for i in range(n)]
    avoid = set()
    busy = {0, n - 1}
    chords = []
    for k, h in individual:
        choices = list(range(n))
        rng.shuffle(choices)
        special = n % 2 and not chords and len(individual) % 2 == 0
        for i in choices:
            x, y = ends(k, i, h)
            a, b = sorted((x // w, y // w))
            if any(z in busy or z in avoid for z in (a, b)) or (
                special and (b - a) % 2
            ):
                continue
            chords.append((a, b))
            busy.update([a, b])
            if w <= 6:
                avoid.update([(a - 1) % n, (a + 1) % n, (b - 1) % n, (b + 1) % n])
            blocked[x // w].add(x % w)
            blocked[y // w].add(y % w)
            sw(k, i, h)
            break
        else:
            raise ValueError(("test chord", w, n, seed))
    held = []
    for k, a, b in pieces:
        for i in range(0, n - 2, 3):
            T = orders[k][i : i + 3]
            if busy.isdisjoint(T):
                busy.update(T)
                held.append((k, i, a, b))
                for j in range(i, i + 3):
                    blocked[orders[k][j]].update(
                        (h + frames[k][j]) % w for h in range(a, b)
                    )
                break
        else:
            raise ValueError("test strip")
    for h in range(w):
        a = e(0, n - 1, h)
        b = v(n - 1 if h % 2 else 0, h)
        E[0].remove(a)
        V.add(a)
        V.remove(b)
        E[0].add(b)
    use = [i for i in range(n - 2) if all(i != a for a, b in chords)]
    signs = {n - 2: 1}
    tree = dict(chords)
    for i in range(n - 3, -1, -1):
        signs[i] = -signs[tree.get(i, i + 1)]
    signs[n - 1] = signs[0]
    if len(use) % 2:
        use.append(next(i for i in range(n - 1) if signs[i] == signs[i + 1]))
        use.sort()

    def ok(i, h):
        return h not in blocked[i] and h not in blocked[i + 1]

    for i, j in zip(use[::2], use[1::2]):
        p, q = next(
            (p, q)
            for p in range(1, w, 2)
            if ok(i, p)
            for q in ((p - 1) % w, (p + 1) % w)
            if ok(j, q)
        )
        sw(0, i, p)
        sw(0, j, q)
    require(full(V) and full(E[0]), "root tree", w, n, counts, seed)
    for k, i, a, b in held:
        for side in (0, 1):
            for h in range(a, b):
                sw(k, i + (side + h) % 2, h)
            if full(V):
                break
            for h in range(a, b):
                sw(k, i + (side + h) % 2, h, True)
        else:
            raise ValueError("both sides failed")
    require(
        Counter(z for G in [V] + E for z in G) == raw and all(full(G) for G in [V] + E),
        "bundle partition",
        w,
        n,
        counts,
        seed,
    )


def bundle_tests():
    cnt = 0
    for w in (4, 6, 8, 10, 12, 14, 16, 18, 22, 26, 30, 32, 48, 62):
        odd = max(t for t in range(1, w + 1, 2) if w % t == 0)
        for n in (75, 76):
            for T in ((w, w, w), (2, odd, odd), (w, odd, w), (w, 1, w), (2, 2, 2)):
                bundle_example(w, n, T, cnt)
                cnt += 1
        for T in ((w, w, w, w), (w, odd, w, odd), (w, w, 1, w)):
            bundle_example(w, 181, T, cnt)
            cnt += 1
        bundle_example(w, 76, (w, w, w), cnt, True)
        cnt += 1
    print("even root labelled bundle traces", cnt)


def long_layer(T, neg, marks, u, m, seam=False):
    """Build the long stack using an arbitrary sextic decomposition."""
    h = len(T)
    U = subgroup(T, [u])
    V = {x: min(T[x][y] for y in U) for x in range(h)}
    q = h // len(U)
    require(h >= 45 and q >= (2 if seam else 3) and m >= q + 3)
    F = solve(h, natural(T, neg, marks))
    components = {i: i for i in set(V.values())}
    choices = [[] for _ in range(3)]
    tree = []

    def pick(j):
        for a, b in sorted(F[j]):
            s, t = V[a], V[b]
            x, y = components[s], components[t]
            if x == y:
                continue
            choices[j].append((a, b))
            tree.append((j, (a, b)))
            for i, value in components.items():
                if value == x:
                    components[i] = y
            return
        raise ValueError("no tree edge")

    def signs():
        D = {V[0]: 1}
        for _ in tree:
            for _, (a, b) in tree:
                s, t = V[a], V[b]
                if s in D:
                    D[t] = -D[s]
                if t in D:
                    D[s] = -D[t]
        require(len(D) == q)
        return D

    if m % 2 == 0:
        pick(1)
        pick(2)
    while len(tree) < q - 1:
        pick(0)
    sign = signs()
    if seam:
        require(m % 2 == 1 and q % 2 == 0)
        ep = choices[0].pop()
        eq = edge(*[T[x][u] for x in ep])
        cycle = tour(h, F[0])
        order = {x: cycle[(i + 1) % h] for i, x in enumerate(cycle)}
        require(eq in F[0] and T[order[ep[0]]][u] == order[T[ep[0]][u]])
    elif q % 2 != m % 2:
        candidates = [
            (j, (a, b))
            for j in range(3)
            for a, b in sorted(F[j])
            if sign[V[a]] == sign[V[b]]
        ]
        if not candidates:
            return False
        j, ex = candidates[0]
        if j:
            require(m % 2 == 1)
            a, b = next((a, b) for a, b in sorted(F[j]) if sign[V[a]] != sign[V[b]])
            for old in choices[0]:
                # Replace an edge on the fundamental path.
                D = {V[a]}
                for _ in tree:
                    for x, y in choices[0]:
                        if (x, y) != old and (V[x] in D or V[y] in D):
                            D.update((V[x], V[y]))
                if V[b] not in D:
                    choices[0].remove(old)
                    choices[j].append((a, b))
                    break
            else:
                raise ValueError("no path edge")
        choices[j].append(ex)
    blocks = {}
    pos = 0
    for j, C in enumerate(choices):
        pos += pos % 2
        for e in C:
            blocks[j, pos] = e
            pos += 1
    require(pos <= m - 1)
    for j in range(3):
        p = tour(h, F[j])
        p += p[:2]
        i = 0
        while i < m - 1:
            if (j, i) in blocks:
                i += 1
                continue
            require(i + 1 < m - 1 and (j, i + 1) not in blocks)
            banned = set()
            for k in range(3):
                if k != j:
                    for at in (i, i + 1):
                        banned.update(blocks.get((k, at), ()))
            avoid = set()
            if seam and j == 0:
                if i == 0:
                    avoid.add(eq)
                if i + 2 == m - 1:
                    avoid.add(ep)
            for at in (i - 1, i + 2):
                Q = blocks.get((j, at), ())
                for x in range(len(Q) - 1):
                    avoid.add(edge(Q[x], Q[x + 1]))
            path = next(
                tuple(p[a : a + 3])
                for a in range(h)
                if banned.isdisjoint(p[a : a + 3])
                and edge(p[a], p[a + 1]) not in avoid
                and edge(p[a + 1], p[a + 2]) not in avoid
            )
            blocks[j, i] = blocks[j, i + 1] = path
            i += 2
    n = m * h
    D = {edge(x, x + h if x + h < n else T[x % h][u]) for x in range(n)}
    cols = [{edge(x + i * h, y + i * h) for x, y in E for i in range(m)} for E in F]
    raw = [e for C in cols + [D] for e in C]

    def act(j, i, x, y, undo=False):
        x += i * h
        y += i * h
        A, B = (D, cols[j]) if undo else (cols[j], D)
        trade(A, B, x, y, x + h, y + h)

    for (j, i), P in blocks.items():
        if len(P) == 2:
            act(j, i, *P)
    if seam:
        a, b = ep
        trade(cols[0], D, (m - 1) * h + a, (m - 1) * h + b, T[a][u], T[b][u])
    require(len(tour(n, D)) == n, "long singleton tree")
    for (j, i), P in blocks.items():
        if len(P) == 2 or (j, i - 1) in blocks and blocks[j, i - 1] is P:
            continue
        for s in range(2):
            for z in range(2):
                v = (s + z) % 2
                act(j, i + z, P[v], P[v + 1])
            if len(tour(n, D)) == n:
                break
            for z in range(2):
                v = (s + z) % 2
                act(j, i + z, P[v], P[v + 1], True)
        else:
            raise ValueError("long pair failed")
    verify(n, raw, cols + [D])
    return True


def long_tests():
    num = 0
    for h, q in (
        (48, 3),
        (48, 4),
        (50, 5),
        (48, 6),
        (56, 7),
        (48, 8),
        (54, 9),
        (50, 10),
        (48, 12),
        (60, 15),
    ):
        T, neg = group((h,))
        for S in ((1, 2, 3), (1, 3, 5)):
            for m in (q + 3, q + 4):
                if m % 2 != 0 and q % 2 == 0 and S == (1, 3, 5):
                    continue
                require(long_layer(T, neg, S, q, m))
                num += 1
    for M in ((2, 24), (4, 12), (2, 2, 12)):
        T, neg = group(M)
        H = [x for x in range(1, 48) if x < neg[x]]
        for S in combinations(H, 3):
            if len(subgroup(T, S)) < 48:
                continue
            require(long_layer(T, neg, S, 2, 96 // M[-1] + 4))
            num += 1
            break
    print("long stack traces", num)
    T, neg = group((56,))
    for q in (2, 4, 8, 14, 28, 56):
        for m in (q + 3, q + 5):
            require(long_layer(T, neg, (1, 3, 5), q % 56, m, True))
    print("long stack seam traces", 12)


def numeric_checks():
    from math import comb

    for p, k in ((4, 12), (6, 19)):
        require(k * comb(k - 3, p) > (p - 1) * comb(k, p))
    for w in range(11, 1000, 2):
        size = 2 * ((w - 4) // 6)
        require(3 * (size + 1) < w)
        require(((w - 2) // size + 1) <= (7 if w == 15 else 6 if w < 29 else 4))
    for w in range(10, 1000, 2):
        L = 2 * (w // 8)
        require((w - 3) // L + 1 <= 6)
        if w & (w - 1) == 0:
            require((w - 3) // L + 1 <= 4)
        R = 2 * ((w - 4) // 6)
        require((w // 2 - 2) // R + 1 <= 3)
    for w in range(4, 68, 2):
        ends = lambda i, j, w=w: edge(i % w, j % w)
        M = {ends(i, i + 1) for i in range(0, w, 2)}
        for p in range(1, w, 2):
            for q in ((p - 1) % w, (p + 1) % w):
                pairs = M.copy()
                for r in (p, q):
                    s = (r + 1) % w
                    a, b = [
                        next(x + y - i for x, y in pairs if i in (x, y)) for i in (r, s)
                    ]
                    require(a != s, "closed component")
                    pairs.remove(ends(a, r))
                    pairs.remove(ends(b, s))
                    pairs.update((ends(a, b), ends(r, s)))
                require(pairs == M, "unrestored matching")


def main(argv=None):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--medium",
        action="store_true",
        help="extend the full census through order 64 and include the larger C4 times elementary binary cases",
    )
    cli.add_argument("--verbose", action="store_true")
    args = cli.parse_args(argv)
    numeric_checks()
    cap_tests()
    cyclic_eight()
    small_sheets()
    ring_tests()
    nested_tests()
    chord_tests()
    nested_three()
    exceptional_tests()
    small_stacks()
    bundle_tests()
    long_tests()
    census(32, args.verbose)
    if args.medium:
        medium()
        c4_binary()
    print("PASS")


if __name__ == "__main__":
    main()
