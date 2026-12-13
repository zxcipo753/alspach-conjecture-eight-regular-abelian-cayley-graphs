#!/usr/bin/env python3
"""Exact checker for the eight-regular theorem and higher-degree results. Standard library, Python 3.8+."""

import gzip
import json
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, prod
from pathlib import Path

DATA_DIR = Path(__file__).resolve().parent.parent / "data"


def require(ok, *msg):
    if not ok:
        raise ValueError(msg)


def edge(x, y):
    return (x, y) if x < y else (y, x)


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


def records(n, loops=False):
    for M in factors(n):
        if len(M) > 3:
            continue
        T, neg = group(M)
        O = [i for i in range(n) if (i <= neg[i] if loops else i < neg[i])]
        ords = [len(subgroup(T, (i,))) for i in range(n)]
        gens = generators(M, T, neg)
        seen = set()
        for S in combinations_with_replacement(O, 3):
            if S in seen:
                continue
            seen.add(S)
            todo = [S]
            for U in todo:
                for P in gens:
                    V = tuple(sorted(P[x] for x in U))
                    if V not in seen:
                        seen.add(V)
                        todo.append(V)
            if len(subgroup(T, S)) != n:
                continue
            typ = "ordinary"
            if min(ords[x] for x in S) <= 2:
                typ = "loop" if not S[0] else "involution"
            elif len(set(S)) == 1:
                typ = "aligned"
            elif len(set(S)) == 2:
                x = next(x for x in S if S.count(x) == 2)
                y = next(y for y in S if S.count(y) == 1)
                if ords[x] == 4 and n >= 12:
                    v = 0
                    for _ in range(n // 4):
                        v = T[v][y]
                    require(v in subgroup(T, (x,)))
                    if n // 4 % 2 != int(v == x or v == neg[x]):
                        typ = "negative"
            yield M, S, T, neg, typ, len(todo)


def treecheck(n, plus, minus, more):
    G = [[] for _ in range(n)]
    for E, sg in [(plus, 0), (minus, 1)]:
        for x, y in E:
            G[x].append((y, sg))
            G[y].append((x, sg))
    L = [0]
    C = {0: 0}
    bad = False
    for x in L:
        for y, sg in G[x]:
            if y in C:
                if C[x] ^ C[y] != sg:
                    bad = True
            else:
                C[y] = C[x] ^ sg
                L.append(y)
    return len(L) == n and (not more or bad)


def path_run(T, need):
    n = len(T[0])
    pos = [{x: j for j, x in enumerate(o)} for o in T]
    for a, b, c in permutations(range(3)):
        if a > c:
            continue
        for x in range(n):
            for h, k, l in product([1, -1], repeat=3):
                f = [T[a][(pos[a][x] + h * j) % n] for j in range(n)]
                for d in range(2 + need[a], n - 4 - need[b] - need[c], 1 + need[a]):
                    M = T[b]
                    i = pos[b][f[d]]
                    s = set(f[: d + 1])
                    Y = [f[d]]
                    for e in range(1, n - d - 2 - need[c]):
                        y = M[(i + k * e) % n]
                        if y in s:
                            break
                        s.add(y)
                        Y.append(y)
                        if e < 2 + need[b] or (need[b] and e % 2 == 0):
                            continue
                        if need[c] and (n - 1 - d - e) % 2 == 0:
                            continue
                        z = pos[c][y]
                        Z = [T[c][(z + l * j) % n] for j in range(n - d - e)]
                        if s.isdisjoint(Z[1:]):
                            return ((a, b, c), (f[: d + 1], Y, Z))


def cap_search(T, need, width):
    # For each pendant cap require any relation of free parities. Use one root frame.
    n = len(T[0])
    for i in range(3):
        if not need[i]:
            continue
        I = [j for j in range(3) if i != j]

        def sat(j):
            lengths = [1] if need[j] else [2, 3]
            for l in lengths:
                for a in range(n):
                    for d in [1] if l < 3 else [1, -1]:
                        yield tuple(T[j][(a + d * k) % n] for k in range(l + 1))

        def edges(R):
            return list(zip(R, R[1:]))

        root = T[i]
        for A in sat(I[0]):
            for B in sat(I[1]):
                if not set(A).isdisjoint(B):
                    continue
                caps = [r for r in (A, B) if len(r) == 2]
                strips = [r for r in (A, B) if len(r) > 2]
                terminals = set(A + B)
                more = (n - len(A) - len(B)) % 2
                m = n - len(A) - len(B) + more
                if m < 0:
                    continue
                ok = set()
                for p in range(n):
                    R = root[p:] + root[:p]
                    if R[0] in terminals or R[-1] in terminals:
                        continue
                    for use in combinations(range(n - 1), m):
                        sub = [(R[x], R[x + 1]) for x in use]
                        ch = caps + [(R[-1], R[0])]
                        ls = sum((edges(X) for X in strips), [])
                        if not treecheck(n, ch, ls + sub, more):
                            continue
                        if more and not any(
                            treecheck(n, ch, ls + sub[:k] + sub[k + 1 :], False)
                            for k in range(len(sub))
                        ):
                            continue
                        # strip phase range for all even widths >= width
                        inc = Counter(x for e in sub for x in e)

                        def safe(r):
                            # t odd, t>=3, bound 2*(t-1)/2<=w/2-1
                            a, b, c = inc[r[0]], inc[r[1]], inc[r[2]]
                            d = inc[r[3]] if len(r) == 4 else 0
                            ext = c + d if len(r) == 4 else 0
                            return (
                                a + 2 * b + c <= 4
                                and (a + 2 * b + c) * (width - 2) + 4 * ext < 4 * width
                                and (
                                    a + 2 * b + c if len(r) == 3 else a + 2 * b + c + d
                                )
                                < width
                            )

                        if not all(map(safe, strips)):
                            continue
                        for word in words(m):
                            if (
                                width < 8
                                and max([sum(word[: k + 1]) for k in range(m)] + [0])
                                > 1
                            ):
                                continue
                            signs = {}
                            for e, s in zip(sub, word):
                                for v in e:
                                    if any(v in c for c in caps):
                                        if signs.setdefault(v, s) != s:
                                            break
                                else:
                                    continue
                                break
                            else:
                                for bits in product([1, -1], repeat=len(caps)):
                                    if all(
                                        x not in signs
                                        or y not in signs
                                        or signs[x] * signs[y] == b
                                        for (x, y), b in zip(caps, bits)
                                    ):
                                        ok.add(bits)
                                if len(ok) == 2 ** len(caps):
                                    return True
    return False


@lru_cache(None)
def passbits(n, A, B, w):
    ok = set()
    capset = A + B
    caps = [A, B]
    for p in range(n):
        R = [(p + i) % n for i in range(n)]
        if R[0] in capset or R[-1] in capset:
            continue
        for omit in combinations(range(n - 1), 2):
            sub = [(R[x], R[x + 1]) for x in range(n - 1) if x not in omit]
            ch = caps + [(R[-1], R[0])]
            if not treecheck(n, ch, sub, True):
                continue
            if not any(
                treecheck(n, ch, sub[:k] + sub[k + 1 :], False) for k in range(len(sub))
            ):
                continue
            for wd in words(n - 3):
                if w < 8 and wd != (1, -1) * ((n - 3) // 2):
                    continue
                F = {}
                for e, s in zip(sub, wd):
                    for v in e:
                        if v in capset and F.setdefault(v, s) != s:
                            break
                    else:
                        continue
                    break
                else:
                    for x, y in product(range(2), repeat=2):
                        if all(
                            u not in F or v not in F or (F[u] != F[v]) == b
                            for (u, v), b in zip(caps, (x, y))
                        ):
                            ok.add((x, y))
                    if len(ok) == 4:
                        return ok
    return ok


def allcap(T, w):
    n = len(T[0])
    for a, b, c in [(0, 1, 2), (1, 0, 2), (2, 0, 1)]:
        d = {v: i for i, v in enumerate(T[a])}

        def chs(O):
            return [edge(d[x], d[y]) for x, y in zip(O, O[1:] + O[:1])]

        U, V = chs(T[b]), chs(T[c])
        no = set()
        for i, A in enumerate(U):
            for j, B in enumerate(V):
                if not set(A).isdisjoint(B):
                    continue
                bits = passbits(n, A, B, w)
                for x, y in bits:
                    no.add((i, j, x, y))
        found = []
        for X in product((0, 1), repeat=n):
            if sum(X) % 2 == 0:
                continue
            ban = {(j, y) for i, j, x, y in no if x == X[i]}
            if any((j, 1 - y) in ban for j, y in ban):
                continue
            if len(ban) == n and sum(1 - y for j, y in ban) % 2 == 0:
                continue
            found.append((X, ban))

        if not found:
            return True


def cap_path(T, need):
    n = len(T[0])
    # cap in middle of path for 1 even, or both ends for 2 even
    for a, b, c in permutations(range(3)):
        if a > c:
            continue
        if (need[a] or need[c]) and need[b]:
            continue
        for x in range(n):
            for h, k, l in product([1, -1], repeat=3):

                def block(a, x, h, d):
                    return [T[a][(T[a].index(x) + h * j) % n] for j in range(d + 1)]

                for d in [1] if need[a] else range(2, n):
                    for e in [1] if need[b] else range(2, n - d):
                        f = n - 1 - d - e
                        if (need[c] and f != 1) or (not need[c] and f < 2):
                            continue
                        A = block(a, x, h, d)
                        B = block(b, A[-1], k, e)
                        C = block(c, B[-1], l, f)
                        if len(set(A + B + C)) == n:
                            return True


def excfits(t, w):
    for need in product((0, 1), repeat=3):
        if path_run(t, need):
            continue
        if not any(need):
            return need
        if cap_path(t, need):
            continue
        if all(need) and len(t[0]) % 2:
            if allcap(t, w):
                continue
        elif cap_search(t, need, w):
            continue
        return need


def lattice(M):
    """List every subgroup, then count generating multisets by subtraction."""
    T, neg = group(M)
    n = len(T)
    cyclic = [subgroup(T, [j]) for j in range(n)]
    seen = {frozenset([0])}
    todo = list(seen)
    for A in todo:
        skip = set(A)
        for j in range(n):
            if j in skip:
                continue
            skip.update(T[j][x] for x in A)
            B = frozenset(T[x][y] for x in A for y in cyclic[j])
            if B not in seen:
                todo.append(B)
                seen.add(B)
    counts = {}
    for B in sorted(todo, key=len):
        k = sum(x <= neg[x] for x in B)
        counts[B] = k * (k + 1) * (k + 2) // 6 - sum(
            c for D, c in counts.items() if D < B
        )
    return len(todo), counts[frozenset(range(n))]


def check_orders(T, S, ts):
    n = len(T)
    require(len(ts) == len(S) and all(sorted(x) == list(range(n)) for x in ts))
    have = Counter(edge(x, y) for row in ts for x, y in zip(row, row[1:] + row[:1]))
    expected = Counter(edge(x, T[s][x]) for s in S for x in range(n))
    require(have == expected, "quotient edge partition", S)


def check_runs(ts, r):
    n = len(ts[0])
    require(len(r) == 3)
    for a, b in zip(ts, r):
        require(3 <= len(b) - 1 < n and len(b) % 2 == 0)
        j = a.index(b[0])
        require(
            any(all(a[(j + s * i) % n] == x for i, x in enumerate(b)) for s in (-1, 1))
        )
    require(r[0][-1] == r[1][0] and r[1][-1] == r[2][0])
    walk = r[0] + r[1][1:] + r[2][1:]
    require(
        sorted(walk[:n]) == list(range(n))
        and len(walk) == n + n % 2
        and (n % 2 == 0 or walk[0] == walk[-1])
    )


def check_scatter(ts, seq, sm):
    n = len(ts[0])
    cores = set(sum((a[:3] for a in ts), []))
    d = len(ts)
    require(d in (3, 4) and len(cores) == 3 * d)
    if d == 4 and ts[0][3] == ts[1][0]:
        require(ts[1][3] == ts[2][0] and all(a[3] not in cores for a in ts[2:]))
    else:
        require(all(a[3] not in cores for a in ts))
    if d == 3:
        bound = 4 if n % 2 else 2
    else:
        bound = 2 if n <= 55 else 3 if n <= 85 else 5
    more = (n - 1 - d) % 2
    inc = [Counter([a[3]]) for a in ts]
    marked = [set() for _ in ts]
    E = [(a[j], a[j + 1]) for a in ts for j in range(3)]
    # The saved sequence is in deletion order.
    for i, j, k in seq[::-1]:
        require(0 <= i < d and 3 <= j < k <= n - 2)
        require(not any(j <= a <= k for a in marked[i]))
        a = ts[i]
        V = set()
        for z in (j, k):
            e = a[z], a[z + 1]
            E.append(e)
            V.update(e)
            inc[i].update(e)
        require(cores.isdisjoint(V))
        cnt = sum(inc[b][x] for x in V for b in range(d) if b != i)
        require(cnt <= bound, "blocked phases")
        marked[i].update([j, k])
    require(len(E) == n - 1 + more and treecheck(n, [], E, more), "tree or odd cycle")
    if d == 3 and n >= 22 and n % 2 == 0:
        p, z, X = sm
        require(sorted(p) == [0, 1, 2] and 0 <= z < n and len(X) == 4)
        a, b, c = (ts[i] for i in p)
        a = a[z:] + a[:z]
        D = set()
        for t, (i, j) in enumerate(X):
            require(
                0 <= i < n - 4 and 0 <= j < n - 4 and i != j and {i, j}.isdisjoint(D)
            )
            D.update([i - 1, i, i + 1, j - 1, j, j + 1])
            row = (b, c)[t // 2]
            require((row.index(a[i]) - row.index(a[j])) % n in (1, n - 1))


# The preceding combinatorial checks are universal. This independent physical
# trace exercises the sides and the height frames on example bundles.
def trace_bundle(ts, seq, w, shifts):
    n = len(ts[0])
    size = w * n

    def v(x, h):
        return w * x + h % w

    def point(i, j, h):
        z, r = divmod(j, n)
        x = ts[i][r]
        offset = (i + 2) * x * x + 3 * r + i
        return v(x, h + offset + z * shifts[i])

    vertical = Counter(edge(v(x, h), v(x, h + 1)) for x in range(n) for h in range(w))
    outer = [
        {edge(point(i, j, h), point(i, j + 1, h)) for j in range(n) for h in range(w)}
        for i in range(len(ts))
    ]
    expected = vertical.copy()
    for R in outer:
        expected.update(R)

    def cuts(i, j, p):
        a, b = point(i, j, p), point(i, j, p + 1)
        c, d = point(i, j + 1, p), point(i, j + 1, p + 1)
        return (edge(a, b), edge(c, d)), (edge(a, c), edge(b, d))

    def attempt(i, ops):
        V, R = zip(*(cuts(i, j, p) for j, p in ops))
        U = [e for pair in V for e in pair]
        if len(set(U)) != len(U) or any(not vertical[e] for e in U):
            return False
        X = [e for pair in R for e in pair]
        require(len(X) == len(set(X)) and all(e in outer[i] for e in X))
        Y = outer[i].difference(X).union(U)
        if not one_circuit(size, [Y], 0):
            return False
        outer[i] = Y
        vertical.subtract(U)
        vertical.update(X)
        return True

    for i, s in enumerate(shifts):
        t = gcd(w, s)
        if t < 3:
            ops = [(0, 0), (1, -1), (2, 0)]
        else:
            l = t - 2 + t % 2
            ops = [(j % 2, j) for j in range(l)] + [(2, l)]
        require(
            any(attempt(i, [(j, x + a) for j, x in ops]) for a in range(w)),
            "initial run",
            n,
            w,
            i,
        )
    for i, j, k in reversed(seq):
        require(
            any(attempt(i, [(j, p), (k, p + e)]) for p in range(w) for e in (1, -1)),
            "gap switches",
            n,
            w,
            i,
            j,
            k,
        )
    require(one_circuit(size, [list(vertical.elements())], 0))
    for R in outer:
        vertical.update(R)
    require(vertical == expected)


def sample_bundles(ts, seq):
    n = len(ts[0])
    if len(ts) == 3:
        tests = (
            [(5, (0, 1, 0)), (6, (2, 3, 0)), (8, (4, 0, 1))]
            if n % 2 == 0
            else [(10, (0, 2, 5)), (12, (3, 4, 6)), (14, (1, 0, 0))]
        )
    else:
        tests = [(11, (1, 0, 0, 0)), (15, (3, 5, 0, 1))]
        if n <= 85:
            tests.append((7, (0, 0, 0, 0)))
        if n <= 55:
            tests.append((5, (0, 0, 0, 0)))
    for w, shifts in tests:
        trace_bundle(ts, seq, w, shifts)
    return len(tests)


def base_census():
    traced = set()
    count_traces = 0
    with gzip.open(DATA_DIR / "orders.jsonl.gz", "rt") as f:
        data = {}
        for line in f:
            M, S, kind, t, *args = json.loads(line)
            key = (tuple(M), tuple(S))
            require(key not in data)
            data[key] = kind, t, args
    total = Counter()
    types = Counter()
    nsub = ng = labelled = 0
    for n in range(6, 77):
        r = defaultdict(int)
        for M, S, T, N, k, w in records(n, True):
            r[M] += w
            total[k] += 1
            if n < 8 or k not in ("ordinary", "aligned"):
                continue
            if k == "aligned" and n >= 13:
                continue
            kind, ts, args = data.pop((M, S))
            types[kind] += 1
            check_orders(T, S, ts)
            if kind == "s":
                require(n >= 12)
                check_scatter(ts, *args)
                if n not in traced:
                    count_traces += sample_bundles(ts, args[0])
                    traced.add(n)
            elif kind == "r":
                check_runs(ts, args[0])
            else:
                require(kind == "f" and 8 <= n <= 13)
                w = 6 if n == 12 else 8
                require(excfits(ts, w) is None, "small base", M, S)
        for M in factors(n):
            if len(M) > 3:
                continue
            g, count = lattice(M)
            require(count == r[M], "independent subgroup count", M)
            nsub += g
            ng += 1
            labelled += count
    require(not data)
    print(
        "Quotients:",
        ng,
        "groups,",
        nsub,
        "subgroups,",
        labelled,
        "generating multisets",
    )
    print("Three-order sample lifts:", count_traces)
    print("Reduced triples:", dict(total), "verified lifts:", dict(types), flush=True)


def lcm(a, b):
    return a * b // gcd(a, b)


def candidates(stack=False):
    X = defaultdict(set)
    if stack:
        sets = [
            (*P, q)
            for d in (1, 2, 4)
            for x, y in combinations_with_replacement(range(1, d + 1), 2)
            for P in [(x, y, d)]
            for q in (2, 3, 4, 5, 6, 7, 8, 12, 16)
        ]
    else:
        sets = [
            P
            for P in combinations_with_replacement(range(2, 8), 4)
            if any(x % 2 == 0 for x in P)
            and all(gcd(a, b) != 1 or gcd(c, d) != 1 for a, b, c, d in permutations(P))
        ]
    for P in sets:
        L = reduce(lcm, P)
        for g in range(1, reduce(gcd, P) + 1):
            if reduce(gcd, P) % g:
                continue
            for M in factors(L * g):
                if L % M[-1] == 0 and all((L * g // j) <= M[-1] for j in P):
                    X[M].add(P)
    return X


def gen_all(stack=False):
    for M, Y in sorted(candidates(stack).items(), key=lambda kv: prod(kv[0])):
        T, neg = group(M)
        n = len(T)
        H = [subgroup(T, [i]) for i in range(n)]
        PO = defaultdict(list)
        for i, j in enumerate(neg):
            if i <= j:
                PO[n // len(H[i])].append(i)
        gs = generators(M, T, neg)
        for P in sorted(Y):
            seen = set()
            for S in product(*(PO[i] for i in P)):
                if (
                    S in seen
                    or tuple(
                        sorted(
                            S[: 3 if stack else 4], key=lambda i: (n // len(H[i]), i)
                        )
                    )
                    != S[: 3 if stack else 4]
                ):
                    continue
                if len(set.intersection(*(H[s] for s in S))) > 1:
                    continue
                if len(subgroup(T, S[:3] if stack else S)) != n:
                    continue
                todo = [S]
                seen.add(S)
                for Z in todo:
                    for perm in gs:
                        V = tuple(
                            sorted(
                                [perm[i] for i in Z[: 3 if stack else 4]],
                                key=lambda x: (n // len(H[x]), x),
                            )
                        )
                        if stack:
                            V += (perm[Z[3]],)
                        if V not in seen:
                            seen.add(V)
                            todo.append(V)
                yield M, T, neg, H, P, S


def split(T, S):
    return any(
        len(subgroup(T, (a, b))) == len(T) == len(subgroup(T, (c, d)))
        for a, b, c, d in permutations(S)
    )


def pos4(T, H, a, b):
    n = len(T) // len(H)
    if n < 3 or a in H or b in H:
        return False
    for x, y in ((a, b), (b, a)):
        if T[x][x] not in H or T[y][y] in H:
            continue
        B = subgroup(T, list(H) + [y])
        if n // 2 >= 3 and ((len(B) == len(T)) == (n % 4 == 0)):
            return False
    return True


def kill(T, H, P, S):
    n = len(T)
    if split(T, S):
        return "split"
    for i, j, k, l in permutations(range(4)):
        a, b, c, d = [S[z] for z in (i, j, k, l)]
        if P[i] in (2, 4) and (n // len(subgroup(T, [b, c, d]))) % 2 == 0:
            return "sheet"
        if T[b][b] in H[a] and T[a][a] in H[b]:
            B = subgroup(T, (a, b))
            if pos4(T, B, c, d):
                return "rings"
    return "left"


def cases():
    for M, T, neg, H, P, S in gen_all(False):
        if kill(T, H, P, S) == "left":
            yield M, S, 1, P
    for M, T, neg, H, P, S in gen_all(True):
        x, y, d, q = P
        if 3 in (x, y):
            continue
        if q >= 8:
            B = H[S[3]]
            if not any(T[s][s] in B for s in S[:3]):
                # repeated x modulo B of order 4 and m>=3
                if q != 16 or not any(
                    T[a][neg[b]] in B or T[a][b] in B
                    for a, b in combinations(S[:3], 2)
                    if T[T[a][a]][T[a][a]] in B
                ):
                    continue
        if d == 4:
            # At min need either negative or mutual pair and third doubles into pair
            def close(a, b, c):
                HA = H[a]
                if len(HA) * 4 != len(T):
                    return False
                if T[b][b] in HA and T[a][a] in H[b]:
                    B = subgroup(T, [a, b])
                    # [J:B] =2. Exterior prism odd m needs u in B; even case negative if u outside B
                    return len(B) * 2 == len(T) and T[c][c] in B
                return (
                    T[b][b] not in HA
                    and (T[b][neg[c]] in HA or T[b][c] in HA)
                    and len(subgroup(T, [a, b])) == len(T)
                )

            if not any(close(*A) for A in permutations(S[:3])):
                continue
        for par in (3, 4):
            if par == 4 and q in [2, 4]:
                continue
            if par == 3 and q % 2 and all(p % 2 for p in P[:3]):
                continue
            if d == 4:

                def valid(a, b, c):
                    if not close(a, b, c):
                        return False
                    if T[b][b] in H[a]:
                        B = subgroup(T, [a, b])
                    else:
                        B = subgroup(T, [a, T[b][b]])
                    return (S[3] in B) == (par == 3)

                if not any(valid(*A) for A in permutations(S[:3])):
                    continue
            yield M, S, par, P


def liftsets(M, S, p, k):
    coords = list(product(*(range(d) for d in M)))
    V = [coords[s] for s in S]
    a = [reduce(lcm, (d // gcd(d, z) for d, z in zip(M, v))) for v in V]
    for R in product(*(range(gcd(d, k)) for d in M)):
        A = []
        for j in range(4):
            shift = sum(z * (a[j] * v // d) for d, v, z in zip(M, V[j], R))
            A.append(
                [
                    u
                    for u in range(k)
                    if gcd(a[j] * u + shift, k) == 1
                    and (j or (a[j] * u + shift - 1) % k == 0)
                ]
            )
        if not all(A):
            continue

        def neg(j, u):
            return (-u - sum(z for z, v in zip(R, V[j]) if v)) % k

        selfinv = [j for j in range(4) if a[j] <= 2]
        for X in product(*A):
            if any(a[j] * k < 3 for j in range(4 if p == 1 else 3)):
                continue
            if any(X[j] > neg(j, X[j]) for j in selfinv if j):
                continue
            if any(
                S[i] == S[j] and (X[i] == X[j] or (a[j] <= 2 and X[i] == neg(j, X[j])))
                for i, j in combinations(range(4 if p == 1 else 3), 2)
            ):
                continue
            if any(
                S[i] == S[j] and X[i] > X[j]
                for i, j in combinations(range(1, 4 if p == 1 else 3), 2)
            ):
                continue
            yield R, X


def getplans():
    with open(DATA_DIR / "schedules.jsonl", "rt", encoding="utf-8") as f:
        for line in f:
            M, S, p, P, z, k, O = json.loads(line)
            yield tuple(M), tuple(S), p, tuple(P), z, k, O


def items():
    for idx, (M, S, p, P, z, k, O) in enumerate(getplans()):
        g = prod(M)
        for l in range(1, k):
            n = g * l
            if p == 1 and n <= 64:
                continue
            if p != 1 and P[-1] == n:
                continue  # product
            for r, x in liftsets(M, S, p, l):
                yield idx, M, S, p, P, z, l, r, x


def actual(M, S, k, R, X):
    C = list(product(*(range(d) for d in M)))
    code = {v: i for i, v in enumerate(C)}
    U = []
    for s, u in zip(S, X):
        V = []
        for z in C:
            b = tuple(a + y for a, y in zip(C[s], z))
            delta = u + sum(r * (a // m) for a, m, r in zip(b, M, R))
            start = k * code[tuple(a % m for a, m in zip(b, M))]
            V.extend(start + (t + delta) % k for t in range(k))
        U.append(V)
    return U


def check_grid(M, S, p, P, k, O):
    # Directed occurrence IDs are (colour, positive tail in the reduced group).
    base, _ = group(M)
    g = len(base)
    n = g * p
    U = [[(x // g) * g + base[s][x % g] for x in range(n)] for s in S]
    if p > 1:
        U[3] = list(range(g, n)) + base[S[3]]
    L = []
    sizes = []
    for a in U:
        comp = []
        name = [-1] * n
        for x in range(n):
            if name[x] != -1:
                continue
            comp.append([])
            while name[x] < 0:
                comp[-1].append(x)
                name[x] = len(comp) - 1
                x = a[x]
        L.append(name)
        sizes.append(len(comp))
    require(sizes == [p * P[i] if i < 3 else P[i] for i in range(4)])
    links = [[] for _ in U]
    dep = [set() for _ in U]
    masks = []
    for op in O:
        i, j, x = op[:3]
        require(i != j and 0 <= i < 4 and 0 <= j < 4 and 0 <= x < n)
        r, s = U[i], U[j]
        a, b = r[x], s[x]
        if len(op) == 3:
            req = [(i, x), (i, b), (j, x), (j, a)]
            links[i].append((L[i][x], L[i][b]))
            links[j].append((L[j][x], L[j][a]))
        else:
            require(len(op) == 4 and op[3] == 2)
            path = [x, b, s[b]]
            require(len(set(L[i][y] for y in path)) == 3)
            links[i].extend((L[i][u], L[i][v]) for u, v in zip(path, path[1:]))
            dep[i].add(j)
            req = [(i, t) for y in path for t in (y, r[y])]
            req.extend((j, t) for y in (x, a, r[a]) for t in (y, s[y]))
        if p > 1:
            require(all(jj != 3 or v < n - g for jj, v in req), "seam touched")
        masks.append(Counter(req))
    for m, B in zip(sizes, links):
        require(
            len(B) in (m - 1, m) and treecheck(m, [], B, len(B) == m),
            "signed circuit graph",
        )
    done = set()
    for _ in range(4):
        done.update(i for i in range(4) if dep[i] <= done)
    require(len(done) == 4, "dependency cycle")
    masks_copy = masks[:]
    used = sum(masks, Counter())
    while masks:
        loss, idx = min(
            (sum(t * (used[z] - t) for z, t in v.items()), i)
            for i, v in enumerate(masks)
        )
        require(loss < k, "translation bound")
        used.subtract(masks.pop(idx))
    if p == 1:
        return
    # Two adjacent undamaged edges are needed in each natural inner circuit
    # of the last layer. Account for all earlier vertex reservations.
    done = []
    for i in sorted(range(3), key=lambda x: (-P[x], x)):
        for name in set(L[i][-g:]):
            row = [x for x in range(n - g, n) if L[i][x] == name]
            damage = sum(v[i, x] for v in masks_copy for x in row)
            blockers = 0
            for j, coset in done:
                blockers += max(
                    sum(L[i][y] == name for y in (x, U[j][x], U[j][U[j][x]]))
                    for x in coset
                )
            require(
                k * len(row) > 2 * damage + 3 * blockers, "path bound", M, S, p, i, name
            )
            done.append((i, row))


def check_layer_rule(M, S, p, P, k, z):
    T, N = group(M)
    if z == "digon":
        require(p == 1 and M == (2, 2) and S == (1, 2, 3, 0))
        return
    require(z in ("odd", "even"))
    if p == 1:
        j = 0 if M in ((6,), (10,), (14,)) else 3 if M == (3, 6) else 1
        inner = S[:j] + S[j + 1 :]
        J = subgroup(T, inner)
        require(len(T) // len(J) in (3, 5, 7))
        U = J & subgroup(T, [S[j]])
        require(z == "odd")
    else:
        J = set(range(len(T)))
        inner = S[:3]
        U = subgroup(T, [S[3]])
        require(p == (3 if z == "odd" else 4))
    q = len(J) // len(U)
    h = len(J) * k
    require(h > 6 * q + 9)
    if z == "even":
        require(q >= 3 and h >= 13 * q and (q != 3 or all(x not in U for x in inner)))
    elif q % 2 == 0:
        if any(x in U for x in inner):
            return
        if all(len(subgroup(T, [x])) == len(J) for x in inner):
            return
        B = [(i, y) for i, x in enumerate(inner) for y in (x, N[x])]
        require(
            any(
                len({a, b, c}) >= 2 and T[T[x][y]][v] in U
                for (a, x), (b, y), (c, v) in product(B, repeat=3)
            )
            and h > 8 * (q - 2)
            and h >= 3 * q
        )


def one_circuit(N, C, i):
    G = [[] for _ in range(N)]
    for x, y in C[i]:
        G[x].append(y)
        G[y].append(x)
    require(all(len(r) == 2 for r in G))
    x, v = -1, 0
    for step in range(N):
        a, b = G[v]
        x, v = v, a if a != x else b
        if not v:
            return step == N - 1
    raise ValueError("open path")


def trace_schedule(M, S, p, P, k, O):
    """Supplementary physical example for every abstract grid certificate."""
    # A prime avoiding all the reduced orders and larger than every bound.
    b = 29
    require(k <= b and prod(M) % b)
    U = actual(M, S, b, [0] * len(M), (1, 2, 3, 4))
    V = stack_rows(U, p)
    n = len(V[0])
    h = len(U[0])
    C = [{edge(x, y) for x, y in enumerate(row)} for row in V]
    raw = set.union(*C)
    require(len(raw) == 4 * n)
    blocks = []
    for op in O:
        i, j, x = op[:3]
        x *= b
        if len(op) == 3:
            F = [[(i, j, x)]]
        else:
            F = [[(i, j, x), (i, j, V[i][V[j][x]])], [(i, j, V[i][x]), (i, j, V[j][x])]]

        def support(ops):
            return {
                (a, t)
                for i, j, x in ops
                for a, t in ((i, x), (i, V[j][x]), (j, x), (j, V[i][x]))
            }

        D = set().union(*(support(ops) for ops in F))
        blocks.append((F, D, Counter((i, v // b) for i, v in D)))
    used = sum((z for _, _, z in blocks), Counter())
    deleted = []
    while blocks:
        cost, a = min(
            (sum(t * (used[x] - t) for x, t in z.items()), a)
            for a, (_, _, z) in enumerate(blocks)
        )
        require(cost < b)
        F, D, H = blocks.pop(a)
        used.subtract(H)
        deleted.append((F, D))
    took = set()
    singles = []
    doubles = []
    for F, D in deleted[::-1]:
        for d in range(b):

            def sh(x):
                return x // b * b + (x + d) % b

            pad = {(i, sh(x)) for i, x in D}
            if pad.isdisjoint(took):
                break
        else:
            raise ValueError("no offset")
        took.update(pad)
        new = [[(i, j, sh(x)) for i, j, x in row] for row in F]
        if len(F) == 1:
            singles += new[0]
        else:
            doubles.append(new)

    def flip(ops, back=False):
        for i, j, x in ops:
            s, t = V[i][x], V[j][x]
            a = V[j][s]
            require(a == V[i][t])
            X, Y = (C[j], C[i]) if back else (C[i], C[j])
            for u, v in ((edge(x, s), edge(x, t)), (edge(t, a), edge(s, a))):
                X.remove(u)
                Y.add(u)
                Y.remove(v)
                X.add(v)

    flip(singles)
    while doubles:
        incoming = {F[0][0][0] for F in doubles}
        for a, F in enumerate(doubles):
            i, j, x = F[0][0]
            if j in incoming:
                continue
            require(one_circuit(n, C, j))
            for row in F:
                flip(row)
                if one_circuit(n, C, j):
                    break
                flip(row, True)
            else:
                raise ValueError("both sides failed")
            doubles.pop(a)
            break
        else:
            raise ValueError("cyclic dependence")
    require(set.union(*C) == raw and all(one_circuit(n, C, i) for i in range(4)))
    if p == 1:
        return
    # Extend by two layers using actual intact paths at the last seed layer.
    picks = []
    taken = set()
    for i in sorted(range(3), key=lambda i: (-P[i], i)):
        seen = set()
        for x in range(n - h, n):
            if x in seen:
                continue
            row = []
            while x not in seen:
                row.append(x)
                seen.add(x)
                x = V[i][x]
            for a in row:
                z = V[i][a]
                y = V[i][z]
                if not taken.isdisjoint((a, z, y)):
                    continue
                if edge(a, z) in C[i] and edge(z, y) in C[i]:
                    picks.append((i, a, z))
                    taken.update((a, z, y))
                    break
            else:
                raise ValueError("extension path missing")
    for x in range(n - h, n):
        C[3].remove(edge(x, V[3][x]))
    V = stack_rows(U, p + 2)
    for i in range(4):
        for x in range(n - (i == 3) * h, n + 2 * h):
            C[i].add(edge(x, V[i][x]))
    n += 2 * h
    for i, x, z in picks:
        for a, b1 in ((x, z), (z, x)):
            ops = [(i, 3, a), (i, 3, b1 + h)]
            flip(ops)
            if one_circuit(n, C, 3):
                break
            flip(ops, True)
        else:
            raise ValueError("extension failed")
    require(set.union(*C) == {edge(x, y) for row in V for x, y in enumerate(row)})
    require(all(one_circuit(n, C, i) for i in range(4)))


def check_schedules():
    rows = list(getplans())
    records_expected = list(cases())
    require([row[:4] for row in rows] == records_expected, "missing schedule")
    C = Counter()
    for M, S, p, P, z, k, O in rows:
        require(isinstance(k, int) and k >= 1)
        if z == "grid":
            check_grid(M, S, p, P, k, O)
            trace_schedule(M, S, p, P, k, O)
        else:
            check_layer_rule(M, S, p, P, k, z)
        C[p, z] += 1
    print(
        "Small indices:",
        dict(Counter(kill(T, H, P, S) for M, T, neg, H, P, S in gen_all(False))),
    )
    print("Layer records before exclusions:", sum(1 for _ in gen_all(True)))
    print("Symbolic schedules:", dict(C), flush=True)


def seed_tasks():
    for idx, M, S, p, P, z, k, R, X in items():
        U = actual(M, S, k, R, X)
        yield p, U
    # Index 11 at width six. The group is cyclic and we have already
    # removed unit jumps and complementary generating pairs.
    for S in combinations([a for a in range(1, 33) if a % 11 and gcd(a, 66) > 1], 3):
        if any(gcd(gcd(x, y), 66) == 1 for x, y in combinations(S, 2)):
            continue
        yield 1, [[(x + s) % 66 for x in range(66)] for s in S + (11,)]


def stack_rows(U, p):
    if p == 1:
        return U
    h = len(U[0])
    return [[h * i + x for i in range(p) for x in row] for row in U[:3]] + [
        list(range(h, p * h)) + U[3]
    ]


def check_partition(U, C):
    n = len(U[0])
    k = len(U)
    require(len(C) == k * n)
    A = [[[] for _ in range(n)] for _ in range(k)]
    for j, V in enumerate(U):
        for x, y in enumerate(V):
            c = C[n * j + x]
            require(0 <= c < k and x != y)
            A[c][x].append(y)
            A[c][y].append(x)
    for B in A:
        require(all(len(z) == 2 for z in B), "degree")
        a, b = -1, 0
        for i in range(n):
            x, y = B[b]
            a, b = b, x if x != a else y
            if b == 0:
                break
        require(b == 0 and i == n - 1, "short physical cycle", n, i)


def check_seed(p, U, line):
    h = len(U[0])
    n = h * p
    V = stack_rows(U, p)
    require(all(len(set(r)) == n for r in V))
    require(len({edge(x, y) for row in V for x, y in enumerate(row)}) == 4 * n)
    s, *t = line.split()
    C = list(map(int, s))
    check_partition(V, C)
    if p == 1:
        require(not t)
        return
    require(len(t) == 7 and C[-h:] == [3] * h)
    F = list(map(int, t[0]))
    check_partition(U[:3], F)
    A, B = [], []
    for i in range(3):
        for e, match in zip(t[1 + 2 * i : 3 + 2 * i], (A, B)):
            j, x = divmod(int(e), h)
            require(0 <= j < 3 and F[j * h + x] == i)
            y = U[j][x]
            match.append((j, x, y))
    edges = set()
    D = defaultdict(list)
    for match in (A, B):
        require(len({v for j, x, y in match for v in (x, y)}) == 6)
        for j, x, y in match:
            require(edge(x, y) not in edges)
            edges.add(edge(x, y))
            D[x].append(y)
            D[y].append(x)
    while D:
        x = next(iter(D))
        reach = {x}
        Q = [x]
        for v in Q:
            for u in D[v]:
                if u not in reach:
                    Q.append(u)
                    reach.add(u)
        require(len(Q) % 2 and any(len(D[v]) == 1 for v in Q))
        for v in Q:
            del D[v]
    w = n + 2 * h
    colors = []
    for i in range(4):
        colors.extend(C[i * n : (i + 1) * n])
        colors.extend((F[i * h : (i + 1) * h] if i < 3 else [3] * h) * 2)
    for a, m in enumerate((A, B)):
        offset = n - h + a * h
        for i, (j, x, y) in enumerate(m):
            for t in (offset, offset + h):
                z = j * w + t + x
                require(colors[z] == i)
                colors[z] = 3
            for v in (x, y):
                z = 3 * w + offset + v
                require(colors[z] == 3)
                colors[z] = i
    check_partition(stack_rows(U, p + 2), colors)


def check_seeds():
    c = Counter()
    with gzip.open(DATA_DIR / "seeds.txt.gz", "rt") as f:
        for p, U in seed_tasks():
            check_seed(p, U, next(f))
            c[p] += 1
        require(not f.read())
    print(
        "Physical certificates by period (1 means a single graph):", dict(c), flush=True
    )


def odd_bases(n):
    for M in factors(n):
        T, neg = group(M)
        O = [i for i in range(n) if i < neg[i]]
        G = generators(M, T, neg)
        seen = set()
        # In a cyclic group all multiplications by units are already in G.
        for S in combinations_with_replacement(O, 4):
            if S in seen:
                continue
            seen.add(S)
            a, b, c, d = S
            if len(M) == 1:
                seen.update(tuple(sorted((P[a], P[b], P[c], P[d]))) for P in G)
            else:
                todo = [S]
                for z in todo:
                    for P in G:
                        u = tuple(sorted(P[x] for x in z))
                        if u not in seen:
                            seen.add(u)
                            todo.append(u)
            if len(set(S)) > 1 and len(subgroup(T, S)) == n:
                yield M, T, neg, S


def four_orders():
    stat = Counter()
    chains = count_traces = 0
    with gzip.open(DATA_DIR / "ten.bin.gz", "rb") as f:
        for n in range(25, 120, 2):
            if n % 3 == 0 or all(n % q for q in range(2, n)):
                continue
            for M, T, neg, S in odd_bases(n):
                h = 4 * n + 3 * ((n - 13) // 2)
                x = f.read(h)
                require(len(x) == h)
                letters = [T[s] for s in S + tuple(neg[s] for s in S)]
                ts = []
                for j in range(4):
                    a = [x[j * n]]
                    for b in x[j * n + 1 : (j + 1) * n]:
                        a.append(letters[b][a[-1]])
                    ts.append(a)
                seq = [x[j : j + 3] for j in range(4 * n, h, 3)]
                check_orders(T, S, ts)
                check_scatter(ts, seq, None)
                if not stat[n] or ts[0][3] == ts[1][0]:
                    count_traces += sample_bundles(ts, seq)
                chains += int(ts[0][3] == ts[1][0])
                stat[n] += 1
        require(not f.read())
    print("Four-order sample lifts:", count_traces)
    print(
        "Four-order certificates:",
        dict(stat),
        sum(stat.values()),
        "total,",
        chains,
        "chains",
        flush=True,
    )


def clear_paths(w, steps, forbidden):
    if not steps:
        return True
    d = steps[0]
    for x in range(w):
        R = {x, (x + d) % w, (x + 2 * d) % w}
        if R.isdisjoint(forbidden) and clear_paths(w, steps[1:], forbidden | R):
            return True
    return False


def small_units(w, S):
    # A unit seam. Each parity of a path must contain all three labels.
    U = {edge(x, x + w if x < 2 * w else (x + 1) % w) for x in range(3 * w)}

    def visit(P, left, right):
        if not left and not right:
            E = U.copy()
            for j, (a, b) in enumerate(zip(P, P[1:])):
                x, y = a + (j % 2) * w, b + (j % 2) * w
                E.remove(edge(x, x + w))
                E.remove(edge(y, y + w))
                E.add(edge(x, y))
                E.add(edge(x + w, y + w))
            return one_circuit(3 * w, [E], 0)
        for j in left:
            for d in (S[j], -S[j]):
                x = (P[-1] + d) % w
                if x not in P and visit(P + [x], right, left - {j}):
                    return True
        return False

    return visit([0], set(range(len(S))), set(range(len(S))))


def small_stack_tests():
    count = Counter()
    for a in combinations_with_replacement((1, 2, 3), 3):
        if len(set(a)) != 1:
            require(small_units(7, a))
            count["unit 7"] += 1
    for w in (16, 25):
        J = [d for d in range(1, (w + 1) // 2) if gcd(d, w) == 1]
        for a in combinations(J, 4):
            require(clear_paths(w, a, set()), "unit paths", w, a)
            count["unit paths"] += 1
    for w in range(5, 73):
        if not w % 3 or w % 4 == 2:
            continue
        for t in range(3, w, 2):
            if w % t or w > 3 * (t + 6):
                continue
            J = [d for d in range(1, (w + 1) // 2) if gcd(d, w) == 1]
            # Normalize the first generating direction to one
            for a in combinations(J[1:], 3):
                require(clear_paths(w, a, set(range(t))), "proper paths", w, t, a)
                count["proper paths"] += 1
    print("Additional stack checks:", dict(count), flush=True)


def port5():
    paths = [
        [[0, 3, 4, 2], [1]],
        [[2, 0, 4, 1, 3]],
        [[3, 2, 1, 0, 4]],
        [[4, 3, 2, 1, 0]],
    ]
    U = Counter()
    for P, order in zip(paths, ([0, 1], [2], [3], [4])):
        require(sorted(sum(P, [])) == list(range(5)))
        require([p[0] for p in P] == order)
        require([(p[-1] - 1) % 5 for p in P] == order[::-1])
        U.update(edge(x, y) for p in P for x, y in zip(p, p[1:]))
    require(U == Counter(edge(v, (v + d) % 5) for d in (1, 1, 2) for v in range(5)))


def main():
    check_schedules()
    base_census()
    check_seeds()
    port5()
    small_stack_tests()
    four_orders()
    print("All checks passed.")


if __name__ == "__main__":
    main()
