"""Small labelled-edge checks for the constructions in PASS3_CLOSURE.md."""


def _require(cond, msg='verification failed'):
    if not cond:
        raise RuntimeError(msg)

from math import gcd


class Factors:
    def __init__(self, n, count):
        self.n = n
        self.count = count
        self.edges = {}
        self.colour = {}

    def add(self, key, u, v, colour):
        _require(key not in self.edges and u != v, "verification failed: key not in self.edges and u != v")
        self.edges[key] = (u, v)
        self.colour[key] = colour

    def components(self, colour):
        adj = [[] for _ in range(self.n)]
        for key, (u, v) in self.edges.items():
            if self.colour[key] == colour:
                adj[u].append(v)
                adj[v].append(u)
        _require(all(len(row) == 2 for row in adj), "verification failed: all(len(row) == 2 for row in adj)")
        visited = set()
        count = 0
        for start in range(self.n):
            if start in visited:
                continue
            count += 1
            stack = [start]
            while stack:
                u = stack.pop()
                if u not in visited:
                    visited.add(u)
                    stack.extend(adj[u])
        return count

    def check(self):
        _require(len(self.edges) == self.n * self.count, "verification failed: len(self.edges) == self.n * self.count")
        _require(all(self.components(c) == 1 for c in range(self.count)), "verification failed: all(self.components(c) == 1 for c in range(self.count))")


def insert_double_layer(graph, cut):
    """Insert two doubled cycles at a mixed cut listed in cyclic x-order."""
    w = len(cut)
    colours = [graph.colour[key] for key in cut]
    _require(set(colours) == {0, 1, 2}, "verification failed: set(colours) == {0, 1, 2}")
    result = Factors(graph.n + 2 * w, 3)
    removed = set(cut)
    for key, (u, v) in graph.edges.items():
        if key not in removed:
            result.add(key, u, v, graph.colour[key])
    for h, key in enumerate(cut):
        u, v = graph.edges[key]
        left = graph.n + h
        right = left + w
        nxt = (h + 1) % w
        result.add(("new-left", h), u, left, colours[h])
        result.add(("new-right", h), right, v, colours[h])
        result.add(("new-middle", h), left, right, colours[nxt])
        for c in range(3):
            if c != colours[nxt]:
                for row in (0, 1):
                    result.add(("new-x", row, h, c), left + row * w, graph.n + row * w + nxt, c)
    result.check()


def odd_collision(f, k):
    W = 3 * f
    s = 3 * pow(k, -1, f)
    g = Factors(2 * W, 3)
    for h in range(W):
        for u in (0, 1):
            g.add(("v", u, h), u * W + h, u * W + (h + 1) % W, 0)
        for c in (1, 2):
            g.add((c, 0, h), h, W + h, c)
            g.add((c, 1, h), W + h, (h + s) % W, c)

    def switch(c, side, h):
        h %= W
        d = s if side else 0
        keys = [("v", side, h), ("v", 1 - side, (h + d) % W), (c, side, h), (c, side, (h + 1) % W)]
        _require([g.colour[key] for key in keys] == [0, 0, c, c], "verification failed: [g.colour[key] for key in keys] == [0, 0, c, c]")
        for key, value in zip(keys, (c, c, 0, 0)):
            g.colour[key] = value

    for side, h in ((0, 0), (0, 4), (1, 2)):
        switch(1, side, h)
    _require(g.components(0) == g.components(1) == 1, "verification failed: g.components(0) == g.components(1) == 1")
    bad = {d % W for d in (0, 4, 2 + s, 2, -s, 4 - s)}
    h = next(h for h in range(W) if h not in bad and (h + 1) % W not in bad)
    initial = g.colour.copy()
    for first in (0, 1):
        g.colour = initial.copy()
        switch(2, first, h)
        switch(2, 1 - first, h + 1)
        if g.components(0) == 1:
            break
    g.check()
    for j in range(3):
        cut = [("v", u, (j + i * s) % W) for i in range(f) for u in (0, 1)]
        if {g.colour[key] for key in cut} == {0, 1, 2}:
            insert_double_layer(g, cut)
            break
    else:
        raise RuntimeError("no mixed interface")


def good_positions(words):
    incoming, row_a, row_b = [[int(x) for x in w] for w in words]
    _require(set(incoming) == {0, 1}, "verification failed: set(incoming) == {0, 1}")
    positive, negative = [], []
    for h, d in enumerate(incoming):
        ordinary = row_a[h - 1] + row_a[h] - d
        seam = row_b[h - 1] + row_b[h] - ordinary
        if ordinary != 1 - d or seam != d:
            continue
        if row_a[h - 1] == row_b[h - 1] == d:
            positive.append(h)
        if row_a[h] == row_b[h] == d:
            negative.append(h)
    return positive, negative


def two_layer_words(f, k):
    """Return the complete two-layer certificate for r=2k, 1 <= k < f."""
    _require(f >= 3 and 1 <= k < f and gcd(f, k) == 1, "verification failed: f >= 3 and 1 <= k < f and gcd(f, k) == 1")
    seeds = {
        (3, 1): ("101000", "201001", "200101"),
        (4, 1): ("00010101", "00102101", "10102100"),
        (5, 2): ("1000100010", "2010100101", "2010101001"),
    }
    operations = []
    while (f, k) not in seeds:
        if k > f // 2:
            operations.append(("reflect", 0, 0))
            k = f - k
        else:
            repeats = (f - max(4, k + 1)) // k
            _require(repeats >= 1, "verification failed: repeats >= 1")
            operations.append(("insert", 2 * k, repeats))
            f -= repeats * k
    word, a, b = seeds[f, k]
    for kind, offset, repeats in reversed(operations):
        if kind == "reflect":
            word, a, b = word[:1] + word[:0:-1], a[::-1], b[::-1]
            continue
        positive, negative = good_positions((word, a, b))
        _require(positive and negative, "verification failed: positive and negative")
        h = positive[0]
        word, a, b = [s[h:] + s[:h] for s in (word, a, b)]
        window = word[:offset]
        omissions = window[1:] + window[:1]
        word = window * repeats + word
        a, b = omissions * repeats + a, omissions * repeats + b
    return word, a, b


def omission(r, incoming, words):
    b = list(map(int, incoming))
    start = b.copy()
    mixed = False
    w, m = len(b), len(words)
    g = Factors(w * m, 3)
    for j, word in enumerate(words):
        mixed |= set(b) == {0, 1, 2}
        o = list(map(int, word))
        q = []
        for h in range(w):
            _require(b[h] in (o[h - 1], o[h]), "verification failed: b[h] in (o[h - 1], o[h])")
            out = o[h - 1] + o[h] - b[h]
            q.append(out)
            u = j * w + h
            for copy, col in enumerate(z for z in range(3) if z != o[h]):
                g.add((j, h, copy), u, j * w + (h + 1) % w, col)
            dest = (j + 1) * w + h if j + 1 < m else (h + r) % w
            g.add((j, h, "y"), u, dest, out)
        b = q
    _require(all(b[h] == start[(h + r) % w] for h in range(w)), "verification failed: all(b[h] == start[(h + r) % w] for h in range(w))")
    _require(mixed, "verification failed: mixed")
    g.check()
    for j in range(m):
        cut = [(j, h, "y") for h in range(w)]
        if {g.colour[key] for key in cut} == {0, 1, 2}:
            insert_double_layer(g, cut)
            break
    else:
        raise RuntimeError("no mixed outgoing interface")


def seven_product(w):
    # Straight cuts between K7 layers. P and R both run from T to U.
    P = (("0124563",), ("164", "2035"), ("326", "4150"), ("52", "60431"))
    R = (("0124563",), ("15", "23064"), ("3520", "416"), ("50431", "62"))
    g = Factors(7 * w, 4)
    for j in range(w):
        template = R if j == w - 1 else P
        outgoing = {}
        for c, paths in enumerate(template):
            for path in paths:
                seq = list(map(int, path))
                if j % 2:
                    seq.reverse()
                for a, b in zip(seq, seq[1:]):
                    g.add((j, min(a, b), max(a, b)), j * 7 + a, j * 7 + b, c)
                outgoing[seq[-1]] = c
        _require(len(outgoing) == 7, "verification failed: len(outgoing) == 7")
        for h, c in outgoing.items():
            g.add((j, h, "z"), j * 7 + h, ((j + 1) % w) * 7 + h, c)
    g.check()


def bundle_check(w, orders, shifts, aligned=False):
    from math import comb

    n = len(orders[0])
    g = Factors(n * w, 4)
    origins = []
    counts = []
    for u in range(n):
        for h in range(w):
            g.add((0, u, h), u * w + h, u * w + (h + 1) % w, 0)
    for j, (order, volts) in enumerate(zip(orders, shifts), 1):
        _require(sorted(order) == list(range(n)), "verification failed: sorted(order) == list(range(n))")
        acc = [0]
        for i, u in enumerate(order):
            v = order[(i + 1) % n]
            for h in range(w):
                g.add((j, i, h), u * w + h, v * w + (h + volts[i]) % w, j)
            acc.append((acc[-1] + volts[i]) % w)
        origins.append(acc)
        counts.append(gcd(w, acc[-1]))

    def switch(j, i, h):
        order, acc = orders[j - 1], origins[j - 1]
        a, b = (acc[i] + h) % w, (acc[i + 1] + h) % w
        u, v = order[i], order[i + 1]
        keys = ((0, u, a), (0, v, b), (j, i, a), (j, i, (a + 1) % w))
        _require([g.colour[key] for key in keys] == [0, 0, j, j], "verification failed: [g.colour[key] for key in keys] == [0, 0, j, j]")
        for key, c in zip(keys, (j, j, 0, 0)):
            g.colour[key] = c

    def root_block(j, start, size, h):
        t = counts[j - 1]
        for z in range(t - 1):
            switch(j, start + z % 2, h + z)
        extra = size - 3
        last = h + t - 2
        i = start + 2
        if extra % 2:
            last = h + t - 1
            switch(j, i, last)
            i += 1
        while i < start + size - 1:
            switch(j, i, last - 1)
            switch(j, i + 1, last)
            i += 2
        _require(g.components(j) == 1, "verification failed: g.components(j) == 1")

    if aligned:
        for j, (start, size) in enumerate(((0, 4), (3, 4), (6, n - 6)), 1):
            for h in range(w):
                keep = g.colour.copy()
                try:
                    root_block(j, start, size, h)
                except RuntimeError:
                    g.colour = keep
                    continue
                break
            else:
                raise RuntimeError("no legal phase")
        g.check()
        return

    ell = 2 * ((w - 4) // 6)
    b = 4 if n % 2 == 0 else 3
    root_block(1, 0, b, 0)
    protected = {u: set() for u in range(n)}
    reserved = set(orders[0][:b])
    tasks = []
    needs = [(t - 1 + ell - 1) // ell for t in counts[1:]]
    pools = []
    for order in orders[1:]:
        pools.append([i for i in range(0, n - 2, 3) if not reserved.intersection(order[i : i + 3])])
    A, B = pools
    aorder, border = orders[1:]
    blocked_by = {i: {j for j in B if set(aorder[i : i + 3]) & set(border[j : j + 3])} for i in A}
    if w >= 58 and n < 45:
        from itertools import combinations

        A, B = A[:10], B[:10]
        triple = next(
            set(t)
            for t in combinations(B, 3)
            if sum(bool(blocked_by[i].intersection(t)) for i in A) <= 6
        )
        chosen = [i for i in A if not blocked_by[i].intersection(triple)][:4]
        unused = [j for j in B if all(j not in blocked_by[i] for i in chosen)]
        if len(unused) >= 4:
            B = unused[:4]
        else:
            short = next(j for j in B if sum(j in blocked_by[i] for i in chosen) == 1)
            last = next(i for i in chosen if short in blocked_by[i])
            chosen.remove(last)
            chosen.append(last)
            B = unused + [short]
        chosen = chosen[: needs[0]]
    else:
        chosen = []
        for step in range(needs[0]):
            remain = needs[0] - step - 1

            def score(i):
                available = set(A) - {i}
                return sum(
                    comb(len(available) - sum(j in blocked_by[h] for h in available), remain)
                    for j in B
                    if j not in blocked_by[i]
                )

            i = max(A, key=score)
            A.remove(i)
            chosen.append(i)
            B = [j for j in B if j not in blocked_by[i]]
        _require(len(B) >= needs[1], "verification failed: len(B) >= needs[1]")
    for j, indices in ((2, chosen), (3, B[: needs[1]])):
        entries = []
        for z, i in enumerate(indices):
            h = z * ell
            length = min(ell, counts[j - 1] - 1 - h)
            entries.append((i, h, length))

        def occupied(phase):
            for i, h, length in entries:
                for p in range(i, i + 3):
                    u = orders[j - 1][p]
                    for d in range(length):
                        yield u, (origins[j - 1][p] + phase + h + d) % w

        phase = next(a for a in range(w) if all(h not in protected[u] for u, h in occupied(a)))
        for u, h in occupied(phase):
            protected[u].add(h)
        tasks.extend((j, i, h + phase, length) for i, h, length in entries)
    for i in range(b - 1, n - 1, 2):
        for h in range(w):
            if all(
                (origins[0][p] + h + d) % w not in protected[orders[0][p]]
                for p in range(i, i + 3)
                for d in (0, 1)
            ):
                break
        else:
            raise RuntimeError("no available height interval")
        before = g.colour.copy()
        for side in (0, 1):
            g.colour = before.copy()
            if g.colour[0, orders[0][i], (origins[0][i] + h + side) % w] != 0:
                continue
            switch(1, i, h + side)
            switch(1, i + 1, h + 1 - side)
            if g.components(1) == 1:
                break
        else:
            raise RuntimeError("both attachment orders failed")
    for j, i, h, length in tasks:
        before = g.colour.copy()
        for side in (0, 1):
            g.colour = before.copy()
            for d in range(length):
                switch(j, i + (side + d) % 2, h + d)
            if g.components(0) == 1:
                break
        _require(g.components(0) == 1, "verification failed: g.components(0) == 1")
    g.check()


def eight_fibre():
    from verifiers.verify_collision_seeds import E, extend

    P = ("0762/1543", "2750/3641", "4206/5317", "6104/7325")
    last = {
        (1, 2): (7, ("054326/17", "270614/35", "4673/5102", "631/75240")),
        (1, 3): (5, ("076324/15", "250416/37", "431/57260", "6453/7102")),
        (3, 2): (5, ("076324/15", "250416/37", "43/571062", "64531/720")),
        (3, 3): (7, ("054326/17", "270614/35", "46731/520", "63/751042")),
    }
    T = tuple((i, i + 1) for i in range(0, 8, 2))
    for (v, L), (last_shift, last_cover) in last.items():
        add = extend(E, 2, v)
        g = Factors(8 * L, 4)
        offset = 0
        for j, (shift, cover) in enumerate([(2, P)] * (L - 1) + [(last_shift, last_cover)]):
            for c, entry in enumerate(cover):
                paths = [tuple(map(int, p)) for p in entry.split("/")]
                _require(tuple(p[0] for p in paths) == T[c], "verification failed: tuple(p[0] for p in paths) == T[c]")
                ports = tuple(add[x][shift] for x in T[c])
                _require(tuple(p[-1] for p in paths) == (ports[::-1] if j == L - 1 else ports), "verification failed: tuple(p[-1] for p in paths) == (ports[::-1] if j == L - 1 else ports)")
                _require(sorted(a for p in paths for a in p) == list(range(8)), "verification failed: sorted(a for p in paths for a in p) == list(range(8))")
                for path in paths:
                    for x, y in zip(path, path[1:]):
                        a, b = add[x][offset], add[y][offset]
                        _require(b != add[a][3], "verification failed: b != add[a][3]")
                        g.add((j, min(a, b), max(a, b)), j * 8 + a, j * 8 + b, c)
                    a = add[path[-1]][offset]
                    b = add[a][4] if j == L - 1 else a
                    g.add((j, a, "z"), j * 8 + a, ((j + 1) % L) * 8 + b, c)
            offset = add[offset][shift]
        _require(add[offset][4] == 0, "verification failed: add[offset][4] == 0")
        g.check()


def large_even_cap_example(n, q, w=256, odd_count=1):
    """Trace the one-cap and multiple-cap schedules with independent edge rotations."""
    from random import Random

    _require(odd_count % 2 == 1 and w % odd_count == 0, "verification failed: odd_count % 2 == 1 and w % odd_count == 0")
    rng = Random(n + q)
    g = Factors(n * w, 4)
    orders = [list(range(n))] + [rng.sample(range(n), n) for _ in range(2)]
    if q == 3 and n % 2:
        for j, pair in enumerate(((60, 63), (160, 164)), 1):
            orders[j] = list(pair) + [a for a in orders[j] if a not in pair]
    origins = []
    for u in range(n):
        for h in range(w):
            g.add((0, u, h), u * w + h, u * w + (h + 1) % w, 0)
    for j, order in enumerate(orders, 1):
        acc = [0]
        for k, u in enumerate(order):
            v = order[(k + 1) % n]
            dest = rng.randrange(w) if k + 1 < n else (odd_count if j > q else 0)
            shift = (dest - acc[-1]) % w
            for h in range(w):
                g.add((j, k, h), u * w + h, v * w + (h + shift) % w, j)
            acc.append(dest)
        origins.append(acc)

    forbidden = set(range(32)) | set(range(n - 32, n))
    omitted = {n - 2, n - 1}
    capped_parity = {}

    def select(j):
        for k, (u, v) in enumerate(zip(orders[j - 1], orders[j - 1][1:])):
            if u not in forbidden and v not in forbidden:
                for a in (u, v):
                    forbidden.update((a - 1, a, a + 1))
                omitted.add(min(u, v))
                return k
        raise RuntimeError("no unused edge")

    def switch(j, k, p):
        order, acc = orders[j - 1], origins[j - 1]
        u, v = order[k : k + 2]
        a, b = (p + acc[k]) % w, (p + acc[k + 1]) % w
        keys = ((0, u, a), (0, v, b), (j, k, a), (j, k, (a + 1) % w))
        _require([g.colour[e] for e in keys] == [0, 0, j, j], "verification failed: [g.colour[e] for e in keys] == [0, 0, j, j]")
        for e, c in zip(keys, (j, j, 0, 0)):
            g.colour[e] = c

    for j in range(1, q + 1):
        order, acc = orders[j - 1], origins[j - 1]
        k = n - 1 if j == 1 else select(j)
        u, v = order[k], order[(k + 1) % n]
        for h in range(w):
            g.colour[j, k, h] = 0
        shift = acc[k + 1] - acc[k]
        for z, bit in ((v, 0), (u, (1 - shift) % 2)):
            capped_parity[z] = 1 - bit
            for h in range(bit, w, 2):
                g.colour[0, z, h] = j
    if (n - q - 1) % 2:
        if q == 3:
            omitted.remove(60)  # odd three-edge root arc to its already fused column 63
        else:
            switch(q + 1, select(q + 1), odd_count - 1)
    protected = {u: set() for u in range(n)}
    chunks = []
    ell = 2 * ((w - 8) // 8) if q == 1 else 2 * (w // 16)
    for j in range(q + 1, 4):
        order = orders[j - 1]
        for h in range(0, odd_count - 1, ell):
            length = min(ell, odd_count - 1 - h)
            k = next(a for a in range(n - 2) if forbidden.isdisjoint(order[a : a + 3]))
            chunks.append((j, k, h, length))
            forbidden.update(order[k : k + 3])
            for i in range(k, k + 3):
                protected[order[i]].update((origins[j - 1][i] + h + z) % w for z in range(length))
    use = [k for k in range(n) if k not in omitted]
    need = {}
    for i, k in enumerate(use):
        for u in (k, k + 1):
            if u in capped_parity:
                need[i] = (capped_parity[u] - origins[0][u]) % 2
    word = [1] * 10
    phase = 1
    for i in range(10, len(use) - 20):
        if i in need:
            word.append(need[i])
        else:
            word.append(phase)
            phase = 1 - phase
    depth = 2 * sum(word) - len(word)
    word.extend([1, 0] * ((20 - depth) // 2) + [0] * depth)
    if q == 1:
        word = [1, 0] * (len(use) // 2)
    _require(len(word) == len(use) and all(word[i] == c for i, c in need.items()), "verification failed: len(word) == len(use) and all(word[i] == c for i, c in need.items())")
    stack = []
    mate = {}
    for i, opening in enumerate(word):
        if opening:
            stack.append(i)
        else:
            mate[stack.pop()] = i
    _require(not stack, "verification failed: not stack")
    active = []
    for i, k in enumerate(use):
        if word[i]:
            end = use[mate[i]]
            for p in range(1, w, 2):
                support = {(p + d) % w for d in (-1, 0, 1, 2)}
                if any(support & busy for _, busy in active):
                    continue
                if all(
                    g.colour[0, u, (h + origins[0][u]) % w] == 0
                    and (h + origins[0][u]) % w not in protected[u]
                    for z, h in ((k, p), (end, p + 1))
                    for u in (z, z + 1)
                ):
                    break
            else:
                raise RuntimeError("no opening height")
            active.append((p, support))
        else:
            p, _ = active.pop()
            p += 1
        switch(1, k, p)
    for j, k, h, length in chunks:
        before = g.colour.copy()
        for side in (0, 1):
            g.colour = before.copy()
            for d in range(length):
                switch(j, k + (d + side) % 2, h + d)
            if g.components(0) == 1:
                break
        else:
            raise RuntimeError("odd satellite strip disconnected the fibre")
    g.check()


def three_inner_units():
    from functools import lru_cache
    from itertools import combinations

    @lru_cache(None)
    def paths(h, t, d):
        masks = []
        for x in range(h):
            vertices = (x, (x + d) % h, (x + 2 * d) % h)
            if min(vertices) >= t:
                masks.append(sum(1 << z for z in vertices))
        return tuple(masks)

    @lru_cache(None)
    def fits(h, t, d, e):
        a, b = paths(h, t, d), paths(h, t, e)
        if not a or not b:
            return False
        if max(len(a), len(b)) > 9:
            return True
        return any(x & y == 0 for x in a for y in b)

    bad = []
    count = 0
    for t in range(3, 76, 2):
        for f in range(3, 3 * (t + 4) // t + 1, 2):
            h = t * f
            units = [x for x in range(2, (h + 1) // 2) if gcd(h, x) == 1]
            for d, e in combinations(units, 2):
                steps = (1, d, e)
                choices = []
                for x in steps:
                    inv = pow(x, -1, h)
                    pair = sorted(min((y * inv) % h, (-y * inv) % h) for y in steps if y != x)
                    choices.append(tuple(pair))
                if (d, e) != min(choices):
                    continue
                count += 1
                if not any(fits(h, t, a, b) for a, b in choices):
                    bad.append((t, h, d, e))
    _require(count == 9637, "verification failed: count == 9637")
    _require(bad == [(t, 3 * t, t - 1, t + 1) for t in range(3, 76, 6)], "verification failed: bad == [(t, 3 * t, t - 1, t + 1) for t in range(3, 76, 6)]")

    even_count = 0
    for t in (3, 5, 7, 9, 11):
        h = 4 * t
        units = [d for d in range(2, h // 2) if gcd(h, d) == 1]
        for d, e in combinations(units, 2):
            steps = (1, d, e)
            choices = [
                tuple(
                    sorted(
                        min((y * pow(x, -1, h)) % h, (-y * pow(x, -1, h)) % h)
                        for y in steps
                        if y != x
                    )
                )
                for x in steps
            ]
            if (d, e) == min(choices):
                even_count += 1
                _require(any(fits(h, t, a, b) for a, b in choices), "verification failed: any(fits(h, t, a, b) for a, b in choices)")
    _require(even_count == 21, "verification failed: even_count == 21")

    T = ((0, 1, 2), (3, 4), (5, 6), (7, 8))
    templates = [
        (3, ("073/184/265", "386/451027", "578/612340", "7642/80531")),
        (6, ("056/137/248", "386270/451", "578043/612", "764/810235")),
        (6, ("05437/18/26", "387651/420", "572/648013", "704/861235")),
    ]
    offset = 0
    g = Factors(27, 4)
    for j, (shift, cover) in enumerate(templates):
        for c, entry in enumerate(cover):
            paths9 = [tuple(map(int, p)) for p in entry.split("/")]
            _require(tuple(p[0] for p in paths9) == T[c], "verification failed: tuple(p[0] for p in paths9) == T[c]")
            _require({p[-1] for p in paths9} == {(a + shift) % 9 for a in T[c]}, "verification failed: {p[-1] for p in paths9} == {(a + shift) % 9 for a in T[c]}")
            _require(sorted(a for p in paths9 for a in p) == list(range(9)), "verification failed: sorted(a for p in paths9 for a in p) == list(range(9))")
            for path in paths9:
                for x, y in zip(path, path[1:]):
                    a, b = (x + offset) % 9, (y + offset) % 9
                    _require((a - b) % 3, "verification failed: (a - b) % 3")
                    g.add((j, min(a, b), max(a, b)), j * 9 + a, j * 9 + b, c)
                a = (path[-1] + offset) % 9
                b = (a + 3) % 9 if j == 2 else a
                g.add((j, a, "z"), j * 9 + a, ((j + 1) % 3) * 9 + b, c)
        offset = (offset + shift) % 9
    g.check()


def cyclic_enlargement(n, steps):
    """Trace both phases of the enlargement proof, including partial helper mergers."""
    from itertools import combinations
    from math import lcm

    g = Factors(n, len(steps))
    indices = [gcd(n, s) for s in steps]
    for i, s in enumerate(steps):
        for u in range(n):
            g.add((i, u), u, (u + s) % n, i)

    def rectangle(i, j, base, spacing, helper_delta):
        si, sj = steps[i], steps[j]
        for translation in range(0, n, spacing):
            v = base + translation
            required = [(i, (v + a * si + b * sj) % n) for a in range(2) for b in range(3)]
            required += [(j, (v + a * si + b * sj) % n) for a in range(3) for b in range(2)]
            if all(g.colour[edge] == edge[0] for edge in required):
                break
        else:
            raise RuntimeError("no clean translate in this sample")
        count_i, count_j = g.components(i), g.components(j)
        before = g.colour.copy()
        for side in (0, 1):
            g.colour = before.copy()
            for b in (0, 1):
                z = v + ((side + b) % 2) * si + b * sj
                for u in (z, z + sj):
                    g.colour[i, u % n] = j
                for u in (z, z + si):
                    g.colour[j, u % n] = i
            if g.components(j) == count_j + helper_delta:
                _require(g.components(i) == count_i - 2, "verification failed: g.components(i) == count_i - 2")
                return
        raise RuntimeError("neither boundary matching works")

    for i, j in combinations(range(len(steps)), 2):
        di, dj = indices[i], indices[j]
        ki, kj = gcd(di, steps[j]), gcd(dj, steps[i])
        spacing = lcm(di, dj)
        partially_merged = set()
        for c in range(ki):
            label_zero = c % kj
            u = next(c + z * steps[i] for z in range(dj) if (c + z * steps[i]) % dj == label_zero)
            for a in range((di // ki - 1) // 2):
                new_helper = dj > kj and label_zero not in partially_merged
                rectangle(i, j, u + 2 * a * steps[j], spacing, -2 if new_helper else 0)
                if new_helper:
                    partially_merged.add(label_zero)
        for c in range(kj):
            start = 2 if c in partially_merged else 0
            for b in range(start, dj // kj - 1, 2):
                rectangle(j, i, c + b * steps[i], spacing, 0)
        indices[i], indices[j] = ki, kj
        _require(g.components(i) == ki and g.components(j) == kj, "verification failed: g.components(i) == ki and g.components(j) == kj")
    g.check()


def main():
    for f in (3, 4, 5, 6, 7, 11, 19):
        for k in range(1, f):
            if gcd(f, k) == 1:
                odd_collision(f, k)
    omission(4, "1000100010", ["2010100101", "2010101001"])
    omission(6, "1000101000", ["2010101001", "2010100101"])
    omission(0, "00012", ["02012", "21201", "10120"])
    omission(0, "00012", ["00012", "00012", "02012", "21201", "10120"])
    for w in (4, 6, 8, 10, 12, 64):
        seven_product(w)
    print("Verified the three-layer collision for every admissible twist at the listed widths,")
    print("the short omission words, mixed-cut insertions, and six K7 products.")

    from random import Random

    for p in (3, 5, 7):
        n = w = p * p
        bundle_check(w, [list(range(n))] * 3, [[v] * n for v in (0, p, 2 * p)], True)
    for w, n in (
        (13, 78),
        (15, 77),
        (15, 78),
        (17, 91),
        (25, 93),
        (18, 90),
        (10, 77),
        (59, 39),
        (63, 42),
        (69, 39),
    ):
        rng = Random(100 * w + n)
        orders = [rng.sample(range(n), n) for _ in range(3)]
        shifts = [[rng.randrange(w) for _ in row] for row in orders]
        for row in shifts:
            row[-1] = (-sum(row[:-1]) + (0 if w % 2 else w // 2)) % w
        bundle_check(w, orders, shifts)
    print(
        "Verified three aligned prime-square benchmarks and ten bundles with independent rotations."
    )

    eight_fibre()
    print("Verified all four remaining order-eight transverse stack certificates.")

    large_even_cap_example(256, 3)
    large_even_cap_example(256, 2)
    large_even_cap_example(257, 3)
    large_even_cap_example(257, 1, 30, 15)
    large_even_cap_example(256, 2, 258, 129)
    print(
        "Verified five even-width cap schedules, including nonprimitive odd satellites and all-even counts at odd base order."
    )

    three_inner_units()
    print(
        "Verified the 9,637 odd and 21 even arithmetic triple checks and the transverse nine-vertex fibre."
    )

    for order in (1575, 3150):
        cyclic_enlargement(order, (9, 15, 21, 35))
    print("Verified the subgroup enlargement construction on two cyclic groups.")

    samples = [(f, k) for f in (*range(3, 36), 43, 56, 83) for k in range(1, f) if gcd(k, f) == 1]
    for f, k in samples:
        incoming, a, b = two_layer_words(f, k)
        omission(2 * k, incoming, (a, b))
        if f >= 4:
            _require(all(good_positions((incoming, a, b))), "verification failed: all(good_positions((incoming, a, b)))")
    print(
        f"Verified the complete Euclidean two-layer construction and four-layer insertion at {len(samples)} twists."
    )


if __name__ == "__main__":
    main()
