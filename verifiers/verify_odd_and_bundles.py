"""odd-order and rotation-bundle. Labelled-edge traces, base witnesses and finite request generators."""


def _require(cond, msg='verification failed'):
    if not cond:
        raise RuntimeError(msg)

from argparse import ArgumentParser
from collections import Counter
import json
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, isqrt, prod
from random import Random


def distinct_factors(n, minimum=3):
    """Invariant factors of nontrivial odd groups with at most three generators."""
    yield (n,)
    for a in range(minimum, n + 1, 2):
        if n % (a * a):
            continue
        yield (a, n // a)
        for b in range(a, n // a + 1, a):
            if n % (a * b * b) == 0:
                yield (a, b, n // (a * b))


class Group:
    def __init__(self, shape):
        self.shape = shape
        self.n = 1
        self.strides = []
        for m in shape:
            self.strides.append(self.n)
            self.n *= m
        self.coords = [
            tuple(x // s % m for s, m in zip(self.strides, shape))
            for x in range(self.n)
        ]
        self.add = [
            [
                sum(
                    (a + b) % m * s
                    for a, b, m, s in zip(
                        self.coords[x], self.coords[y], shape, self.strides
                    )
                )
                for y in range(self.n)
            ]
            for x in range(self.n)
        ]
        self.neg = [row.index(0) for row in self.add]
        self.sign = [min(i, v) for i, v in enumerate(self.neg)]

    def span(self, generators):
        seen = {0}
        todo = [0]
        while todo:
            u = todo.pop()
            for s in generators:
                v = self.add[u][s]
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        return seen

    def canonical_triples(self):
        # Every generating triple of C_p^3 is an ordered basis.
        if len(self.shape) == 3 and len(set(self.shape)) == 1:
            p = self.shape[0]
            if all(p % d for d in range(2, isqrt(p) + 1)):
                yield tuple(self.strides)
                return
        powers = []
        for x in range(self.n):
            row = [0]
            for _ in range(max(self.shape)):
                row.append(self.add[row[-1]][x])
            powers.append(row)
        possible = [[x for x in range(self.n) if powers[x][m] == 0] for m in self.shape]
        automorphisms = []
        for gen in product(*possible):
            if len(self.span(gen)) != self.n:
                continue
            mapping = []
            for v in self.coords:
                y = 0
                for x, k in zip(gen, v):
                    y = self.add[y][powers[x][k]]
                mapping.append(self.sign[y])
            automorphisms.append(mapping)
        seen = set()
        reps = sorted(set(self.sign[1:]))
        for m in combinations_with_replacement(reps, 3):
            if m in seen:
                continue
            for f in automorphisms:
                seen.add(tuple(sorted(f[v] for v in m)))
            if len(self.span(m)) == self.n:
                yield m


# Each line encodes three unsigned base steps, three closed tours (closure
# implicit), then the three directed runs of the spanning path.
NINE_CYCLIC = """
111 012345678 012345678 012345678 012 234 45678
112 012345678 012345687 024675318 765 543 31802
113 012345678 036714528 012347856 08765 541 123
114 012345678 048372615 012345678 012 27384 456
123 012345678 024136857 035281746 34567 702 281
124 012345678 024618357 048627315 123 3570 0486
133 014782563 032854176 063471258 0365 582 2174
"""
NINE_PLANE = """
113 012534786 014536782 021768543 012 28763 345
134 012345678 041728536 025168473 210 06358 847
"""
FIFTEEN = """
111 0123456789abcde 0123456789abcde 0123456789abcde 012 234 456789abcde
112 0123456789abcde 0123465789abcde 024531eca8679bd 543 321 1eca8679bd0
113 0123456789abcde 034569a78be21dc 0147632589cbade 23456789abc cd1 10e
114 0123456789abcde 01c84567ba9d23e 0437895126aedcb 0123456789 9ab bcde
115 0123456789abcde 01b65a9872cd34e 0549ed832167cba 456789abcde e01 123
116 0123456789abcde 065b21789a43cde 01abc67d45e8239 9876543210 0edc cba
117 0123456789abcde 07e6d5c4b3a2918 0123456789abcde 012 2a3b4c5d6e7 789
123 0123456789abcde 0c97524631eb8ad 02eca741db96853 456789abcde e13 302
124 0123456789abcde 0246a8ce13579bd 04862d951cae37b 876 6420db9 951cae3
125 0ac27531b9e468d 0123456789abcde 02497ce16bd38a5 135 56789abcde0 024
126 0123456789abcde 06ca8e5b24d7139 02864a1ec3579bd 12345 5e8ac60 0db97
133 01452367a98bedc 0e258741dabc963 0347ad12eb8569c 8be e25 569c0347ad1
134 0123456789abcde 0362eb859c1da74 0b73ea69d25148c 789abcde e26304 415
135 0a7854e23d1b69c 0e98dabc7256143 012cdeb836749a5 9c0a7 7256143 38bed
136 03cb8e214567da9 0edc9825ba17436 01d4a785eb2396c e8b b52 2396c01d4a7
145 0123456789abcde 048d372c1b6ae95 0b7c83e49d2615a 123 3d84059ea6b b7c
146 0123456789abcde 04d7395b28ea1c6 0b715e3c84a62d9 10ed d7395b2 26a48c
155 0549ed832c761ba 016bc278d34e9a5 0e4983dc721b65a 50ab b61 127cd3894e
156 0123456789abcde 05a4d8e93c72b16 094e5b6c283d71a 012 27c39e8d4a5 5b6
166 0982b56c34a17de 01a93cb28e54d76 06cd4ab5e871239 a17 7d45e82bc c6093
335 0369c274eb1d85a 052eb836941da7c 03da7416b852e9c 69c c052eb83 3da741
355 058d361be49c27a 05ad38b6149e27c 038d1b69e47c25a 50a ad38b6149e2 2c7
356 05a7c6b82e41d39 0385be9c27d4a16 0c369471b25e8da e28 85b b174963c0ad
"""


def wrap_pairs(path):
    return list(zip(path, path[1:] + path[:1]))


def unordered(u, v):
    return (min(u, v), max(u, v))


def records(shape):
    table = {(9,): NINE_CYCLIC, (3, 3): NINE_PLANE, (15,): FIFTEEN}[shape]
    for row in table.strip().splitlines():
        words = [tuple(int(c, 16) for c in s) for s in row.split()]
        yield words[0], words[1:4], words[4:]


def run_indices(tour, run):
    n = len(tour)
    k = tour.index(run[0])
    step = 1 if tour[(k + 1) % n] == run[1] else -1
    _require(all(tour[(k + step * j) % n] == v for j, v in enumerate(run)), "verification failed: all(tour[(k + step * j) % n] == v for j, v in enumerate(run))")
    return [
        ((k + step * j) if step == 1 else (k + step * j - 1)) % n
        for j in range(len(run) - 1)
    ]


def check_witness(group, marks, tours, runs):
    _require(len(marks) == len(tours) == len(runs) == 3, "verification failed: len(marks) == len(tours) == len(runs) == 3")
    _require(all(0 < s < group.n for s in marks), "verification failed: all(0 < s < group.n for s in marks)")
    wanted = Counter(
        unordered(x, group.add[x][s]) for x in range(group.n) for s in marks
    )
    have = Counter(unordered(x, y) for tour in tours for x, y in wrap_pairs(tour))
    _require(wanted == have, "verification failed: wanted == have")
    for t, run in zip(tours, runs):
        _require(sorted(t) == list(range(group.n)) and len(run) >= 3, "verification failed: sorted(t) == list(range(group.n)) and len(run) >= 3")
        run_indices(t, run)
    _require(runs[0][-1] == runs[1][0] and runs[1][-1] == runs[2][0], "verification failed: runs[0][-1] == runs[1][0] and runs[1][-1] == runs[2][0]")
    _require(sorted(runs[0] + runs[1][1:] + runs[2][1:]) == list(range(group.n)), "verification failed: sorted(runs[0] + runs[1][1:] + runs[2][1:]) == list(range(group.n))")


def base_checks(shape):
    group = Group(shape)
    found = set()
    for marks, tours, runs in records(shape):
        _require(marks not in found, "verification failed: marks not in found")
        found.add(marks)
        check_witness(group, marks, tours, runs)
    _require(found == set(group.canonical_triples()), "verification failed: found == set(group.canonical_triples())")
    return len(found)


class Bundle:
    """Occurrence IDs distinguish lifts of parallel base edges."""

    def __init__(self, w, tours, shifts):
        self.w = w
        self.n = n = len(tours[0])
        self.tours, self.shifts = tours, shifts
        self.ends, self.colours, self.counts = [], [], []
        for u in range(n):
            for h in range(w):
                self.add(u * w + h, u * w + (h + 1) % w, 0)
        for j, (tour, vol) in enumerate(zip(tours, shifts), 1):
            _require(sorted(tour) == list(range(n)) and len(vol) == n, "verification failed: sorted(tour) == list(range(n)) and len(vol) == n")
            self.counts.append(gcd(w, sum(vol)))
            for i, (u, v) in enumerate(wrap_pairs(tour)):
                for h in range(w):
                    self.add(u * w + h, v * w + (h + vol[i]) % w, j)

    def add(self, u, v, colour):
        self.ends.append((u, v))
        self.colours.append(colour)

    def components(self, colour):
        adj = [[] for _ in range(self.n * self.w)]
        for (u, v), c in zip(self.ends, self.colours):
            if c == colour:
                adj[u].append(v)
                adj[v].append(u)
        _require(all(len(row) == 2 for row in adj), "verification failed: all(len(row) == 2 for row in adj)")
        seen = set()
        count = 0
        for i in range(len(adj)):
            if i in seen:
                continue
            count += 1
            todo = [i]
            while todo:
                v = todo.pop()
                if v not in seen:
                    seen.add(v)
                    todo.extend(adj[v])
        return count

    def check(self):
        _require(len(self.ends) == len(self.colours) == 4 * self.n * self.w, "verification failed: len(self.ends) == len(self.colours) == 4 * self.n * self.w")
        _require(all(self.components(c) == 1 for c in range(4)), "verification failed: all(self.components(c) == 1 for c in range(4))")

    def frame(self, j, run):
        edges = run_indices(self.tours[j - 1], run)
        origins = [0]
        tour, shifts = self.tours[j - 1], self.shifts[j - 1]
        for u, i in zip(run, edges):
            ds = shifts[i] if u == tour[i] else -shifts[i]
            origins.append((origins[-1] + ds) % self.w)
        return edges, origins

    def square(self, j, u, v, e, a, b):
        w, n = self.w, self.n
        s = a if self.tours[j - 1][e] == u else b
        ids = [u * w + a, v * w + b, (j * n + e) * w + s, (j * n + e) * w + (s + 1) % w]
        _require([self.colours[q] for q in ids] == [0, 0, j, j], "verification failed: [self.colours[q] for q in ids] == [0, 0, j, j]")
        for q, c in zip(ids, (j, j, 0, 0)):
            self.colours[q] = c

    def block_moves(self, j, run):
        t, s = self.counts[j - 1], len(run) - 1
        if t == 1:
            # A primitive factor can start an even number of attachments
            # with the two possible transposed strips.
            start = [(0, 0)] if s % 2 else [(0, 0), (1, 1)]
        elif t % 2:
            start = [(k % 2, k) for k in range(t - 1)]
            if (s - 2) % 2:
                start.append((2, t - 1))
        elif t == 2:
            _require(s % 2 == 1, "verification failed: s % 2 == 1")
            start = [(0, 0)]
        else:
            _require(s % 2 == 1 and s >= 3, "verification failed: s % 2 == 1 and s >= 3")
            start = [(k % 2, k) for k in range(t - 2)] + [(2, t - 2)]
        variants = [start]
        if t == 1 and s % 2 == 0:
            variants.append([(0, 1), (1, 0)])
        ans = []
        for initial in variants:
            k, p = initial[-1]
            tail = [(i, p - 1 if (i - k) % 2 else p) for i in range(k + 1, s)]
            ans.append(initial + tail)
        return ans

    def block(self, j, run):
        edges, origins = self.frame(j, run)
        for moves in self.block_moves(j, run):
            for phase in range(self.w):
                switches = []
                for i, k in moves:
                    a, b = ((origins[p] + phase + k) % self.w for p in (i, i + 1))
                    switches.append((run[i], run[i + 1], edges[i], a, b))
                if any(
                    self.colours[u * self.w + a] or self.colours[v * self.w + b]
                    for u, v, _, a, b in switches
                ):
                    continue
                saved = self.colours[:]
                for op in switches:
                    self.square(j, *op)
                if self.components(j) == 1:
                    return
                self.colours = saved
        raise RuntimeError("no block phase or side")

    def use_runs(self, runs):
        for j, run in enumerate(runs, 1):
            self.block(j, run)
        self.check()


def rotated_shifts(n, w, counts, rng):
    out = []
    for t in counts:
        vals = [rng.randrange(w) for _ in range(n - 1)]
        vals.append((t - sum(vals)) % w)
        out.append(vals)
    return out


def crossing(e, f):
    a, b = sorted(e)
    x, y = f
    return (a < x < b) != (a < y < b)


def path_obstruction(h):
    """With step one, parity is even precisely when the two long edges do not cross."""
    k = h // 2
    a = (0, k - 1)
    noncross = []
    for x in range(h):
        b = (x, (x + k) % h)
        if set(a).isdisjoint(b) and not crossing(a, b):
            noncross.append(b)
            _require({(x - k) % h, (x + 2 * k) % h} == set(a), "verification failed: {(x - k) % h, (x + 2 * k) % h} == set(a)")
    _require(noncross == [(k, 2 * k)], "verification failed: noncross == [(k, 2 * k)]")
    return len(noncross)


def composite(n):
    return n > 1 and any(n % d == 0 for d in range(2, isqrt(n) + 1))


def order_requests(known=(9, 15)):
    for n in range(9, 77, 2):
        if composite(n) and n not in known:
            for shape in distinct_factors(n):
                for m in Group(shape).canonical_triples():
                    if len(set(m)) > 1:  # tripled generating cycle, already aligned
                        yield n, shape, m


def lcm(a, b):
    return a // gcd(a, b) * b


def first_switches(d, e, p):
    r, t = d // p, e // p
    return p * (max(r, t) - 1 if min(r, t) == 1 else r + t - 4)


def charged_bound(D, p, q, cost1, cost2):
    if p == q == 1:
        return 0
    lo, hi = sorted((cost1, cost2))
    later = 2 * (p + q) - 6
    return max(
        p * q * (2 * (lo + hi) + 4 * later),
        min(D, p * q) * (4 * lo + 6 * hi + 10 * later),
    )


def uniform_cost_bound(D, prime_pair=False):
    ps = list(range(1, D // 3 + 1, 2))
    costs = {
        p: max(
            first_switches(d, e, p)
            for d in range(p, D + 1, 2 * p)
            for e in range(p, D + 1, 2 * p)
        )
        for p in ps
    }
    return max(
        charged_bound(D, p, q, costs[p], costs[q])
        for p in ([1] if prime_pair else ps)
        for q in ps
    )


def cyclic_remainder():
    # Odd order only. Counts are for the arithmetic filters in the report.
    # Bypass 4,350 by treating the three width thresholds separately at each n.
    ds = list(range(3, 76, 2))
    candidates = combinations_with_replacement(ds, 4)
    for d in candidates:
        if gcd(*d) != 1:
            continue
        sums = sum(d) - 4
        choices = [
            (gcd(d[0], d[i]), gcd(*(d[j] for j in range(1, 4) if j != i)))
            for i in range(1, 4)
        ]
        if (1, 1) in choices:
            continue
        sinks = [x for x in set(d) if not any(y != x and y % x == 0 for y in d)]
        if any(d.count(x) != 1 for x in sinks):
            continue
        if any(x in (9, 15) for x in sinks) or not any(map(composite, sinks)):
            continue
        D = max(d)
        nmax = 4 * sums * min(max(p * q, 3 * min(p * q, D)) for p, q in choices)
        for i, (p, q) in enumerate(choices, 1):
            other = [d[j] for j in range(1, 4) if j != i]
            nmax = min(
                nmax,
                charged_bound(
                    D, p, q, first_switches(d[0], d[i], p), first_switches(*other, q)
                ),
            )
        per = 1
        for x in d:
            per = lcm(per, x)
        for n in range(per, nmax + 1, 2 * per):
            if n <= 16 or any(n // x < 3 for x in d):
                continue
            if any(
                x >= 39
                and n // x >= 58
                or x >= 45
                and n // x >= 28
                or x >= 33
                and n // x >= 409
                for x in sinks
            ):
                continue
            natural_exit = False
            for i, x in enumerate(d):
                outside = d[:i] + d[i + 1 :]
                if any(gcd(x, y) != 1 for y in outside):
                    continue
                w = n // x
                if (
                    x >= 17
                    and w > 3 * sorted(outside)[1]
                    or any(
                        w > 3 * (a + 1) * (b - 1) and w > 3 * (a + b) * (c - 1)
                        for a, b, c in permutations(outside)
                    )
                ):
                    natural_exit = True
                    break
            if natural_exit:
                continue
            if any(
                d.count(x)
                > sum(gcd(k, n // x) == 1 for k in range(1, (n // x + 1) // 2))
                for x in set(d)
                if d.count(x) > 1
            ):
                continue
            yield d, n


def triples(tour):
    return [
        tuple(tour[(i + k) % len(tour)] for k in range(3)) for i in range(len(tour))
    ]


def choose_strip_triples(tours):
    """Return one base-only plan. A None result leaves this sufficient test open."""
    root = tours[0]
    pools = [triples(t) for t in tours[1:]]
    for start in range(len(root)):
        order = root[start:] + root[:start]
        initial = set(order[:3])
        rectangles = [tuple(order[i : i + 3]) for i in range(2, len(root) - 1, 2)]
        for main0 in pools[0]:
            if not initial.isdisjoint(main0):
                continue
            for main1 in pools[1]:
                if (initial | set(main0)).intersection(main1):
                    continue
                main = (main0, main1)
                plans = []
                for rect in rectangles:
                    rv = set(rect)
                    choices = []
                    for j in (0, 1):
                        if rv.isdisjoint(main[j]):
                            choices.append([()])
                        else:
                            forbidden = rv | initial | set(main[1 - j])
                            choices.append(
                                [p for p in pools[j] if forbidden.isdisjoint(p)]
                            )
                    pair = next(
                        (
                            (a, b)
                            for a in choices[0]
                            for b in choices[1]
                            if set(a).isdisjoint(b)
                        ),
                        None,
                    )
                    if pair is None:
                        break
                    plans.append((rect, pair))
                else:
                    return order, main, plans
    return None


def strip_routing(g, tours, plan):
    """All-odd counts, odd N. Supersets of the possible switches guide reservations."""
    w = g.w
    order, main, plans = plan
    _require(all(t % 2 for t in g.counts), "verification failed: all(t % 2 for t in g.counts)")
    g.block(1, order[:3])
    # Coherent label origins for a colour along its whole cycle except at the seam.
    label_origins = []
    for j, tour in enumerate(tours):
        z = 0
        orig = {}
        for i, u in enumerate(tour):
            orig[u] = z
            z = (z + g.shifts[j][i]) % w
        label_origins.append(orig)

    def frame_at(j, path):
        idx, rel = g.frame(j, path)
        return idx, [(x + label_origins[j - 1][path[0]]) % w for x in rel]

    main_orig = [
        dict(zip(path, frame_at(j, path)[1])) for j, path in enumerate(main, 2)
    ]
    chosen = {}
    repairs = [{}, {}]
    earlier = [set(), set(), set()]  # root, colour-2 backups, colour-3 backups
    marked = set(main[0] + main[1])
    for rect, backs in sorted(plans, key=lambda p: -len(marked.intersection(p[0]))):
        re, ro = frame_at(1, rect)
        for phase in range(w):
            root = {(u, (h + phase + d) % w) for u, h in zip(rect, ro) for d in (0, 1)}
            masks = [set(), set()]
            jobs = [set(), set()]
            for j, back in enumerate(backs):
                if not back:
                    continue
                for u, h in root:
                    if u in main_orig[j]:
                        k = (h - main_orig[j][u]) % w
                        if k < g.counts[j + 1] - 1:
                            jobs[j].add(k - k % 2)
                fo = frame_at(j + 2, back)[1]
                masks[j] = {
                    (u, (h + k + d) % w)
                    for u, h in zip(back, fo)
                    for k in jobs[j]
                    for d in (0, 1)
                }
            if (
                not root.isdisjoint(earlier[0] | earlier[1] | earlier[2])
                or not masks[0].isdisjoint(earlier[0] | earlier[2])
                or not masks[1].isdisjoint(earlier[0] | earlier[1])
            ):
                continue
            chosen[rect] = (re, ro, phase)
            for j, back in enumerate(backs):
                for k in jobs[j]:
                    repairs[j][k] = back
            for used, more in zip(earlier, [root] + masks):
                used.update(more)
            break
        else:
            raise ValueError("phase test exhausted at this width")

    def attempt(j, operations, colour):
        old = g.colours[:]
        for switches in operations:
            g.colours = old[:]
            for op in switches:
                u, v, e, a, b = op
                h = a if tours[j - 1][e] == u else b
                h_ids = [(j * g.n + e) * w + h, (j * g.n + e) * w + (h + 1) % w]
                if (
                    g.colours[u * w + a]
                    or g.colours[v * w + b]
                    or any(g.colours[i] != j for i in h_ids)
                ):
                    break
                g.square(j, *op)
            else:
                if g.components(colour) == 1:
                    return
        raise RuntimeError("neither strip side works")

    for rect, _ in plans:
        edges, oo, phase = chosen[rect]

        def root_ops(side):
            ans = []
            for i, d in enumerate((side, 1 - side)):
                ans.append(
                    (
                        rect[i],
                        rect[i + 1],
                        edges[i],
                        (oo[i] + phase + d) % w,
                        (oo[i + 1] + phase + d) % w,
                    )
                )
            return ans

        attempt(1, [root_ops(0), root_ops(1)], 1)
    for j in (2, 3):
        for k in range(0, g.counts[j - 1] - 1, 2):
            path = repairs[j - 2].get(k, main[j - 2])
            edges, oo = frame_at(j, path)

            def sat_ops(side):
                ans = []
                for d, i in enumerate((side, 1 - side)):
                    ans.append(
                        (
                            path[i],
                            path[i + 1],
                            edges[i],
                            (oo[i] + k + d) % w,
                            (oo[i + 1] + k + d) % w,
                        )
                    )
                return ans

            attempt(j, [sat_ops(0), sat_ops(1)], 0)
    g.check()


def traces():
    rng = Random(419)
    total = 0
    for shape in ((9,), (3, 3), (15,)):
        base_checks(shape)
        for _, tours, runs in records(shape):
            for w, ts in (
                (3, (3, 3, 3)),
                (5, (1, 5, 1)),
                (9, (9, 3, 9)),
                (12, (3, 1, 3)),
            ):
                g = Bundle(w, tours, rotated_shifts(len(tours[0]), w, ts, rng))
                g.use_runs(runs)
                total += 1
    # Cyclic runs with unrelated orders off each prescribed segment.
    for n, w, ts in (
        (9, 4, (4, 2, 4)),
        (11, 6, (2, 6, 2)),
        (13, 8, (8, 4, 2)),
        (15, 10, (10, 2, 10)),
        (17, 12, (6, 12, 4)),
        (19, 16, (2, 8, 16)),
    ):
        runs = [tuple(range(4)), tuple(range(3, 7)), tuple(range(6, n)) + (0,)]
        tours = []
        for path in runs:
            other = sorted(set(range(n)) - set(path))
            rng.shuffle(other)
            tours.append(path + tuple(other))
        g = Bundle(w, tours, rotated_shifts(n, w, ts, rng))
        g.use_runs(runs)
        total += 1
    # Include the sharp corner of the proved rectangle with every lift
    # count equal to the width, as well as smaller successful phase tests.
    for n, w, ts in (
        (15, 35, (35, 35, 35)),
        (21, 33, (11, 33, 33)),
        (33, 45, (45, 15, 45)),
        (33, 409, (409, 409, 409)),
    ):
        tours = []
        for j in range(3):
            o = list(range(n))
            rng.shuffle(o)
            tours.append(tuple(o))
        plan = choose_strip_triples(tours)
        _require(plan is not None, "verification failed: plan is not None")
        strip_routing(Bundle(w, tours, rotated_shifts(n, w, ts, rng)), tours, plan)
        total += 1
    return total


def split_two(tours, operated):
    """Complete two independent L edges to balanced alternating paths."""
    (a, b), (c, d) = operated
    _require(len({a, b, c, d}) == 4, "verification failed: len({a, b, c, d}) == 4")
    edge_sets = [{unordered(u, v) for u, v in wrap_pairs(t)} for t in tours]
    ports = {a, b, c, d}
    for j in (0, 1):
        for x, y in product((a, b), (c, d)):
            if unordered(x, y) not in edge_sets[j]:
                continue
            rem = ports - {x, y}
            out = next(
                edge
                for edge in edge_sets[1 - j]
                if len(rem.intersection(edge)) == 1
                and len(ports.intersection(edge)) == 1
            )
            result = [None, None]
            result[j], result[1 - j] = unordered(x, y), out
            return result
    for e, f in product(edge_sets[0], edge_sets[1]):
        if (
            len(set(e) & {a, b}) == 1
            and len(set(f) & {c, d}) == 1
            and set(e).isdisjoint(f)
        ):
            return [e, f]
    raise RuntimeError("balanced two-edge extension failed")


def seam_example(h, periods):
    # Mixed nonunit inner jumps. Directions 2 and 3 on an even h coprime to 3.
    # Merge the two 2-circuits by switching with the natural 3-cycle.
    def toured(edges):
        adj = [[] for _ in range(h)]
        for a, b in edges:
            adj[a].append(b)
            adj[b].append(a)
        _require(all(len(x) == 2 for x in adj), "verification failed: all(len(x) == 2 for x in adj)")
        t = [0, adj[0][0]]
        while t[-1] != 0:
            p, v = t[-2:]
            t.append(next(x for x in adj[v] if x != p))
        _require(len(t) == h + 1, "verification failed: len(t) == h + 1")
        return tuple(t[:-1])

    es = [{unordered(x, (x + s) % h) for x in range(h)} for s in (2, 3)]
    two = {unordered(0, 2), unordered(3, 5)}
    three = {unordered(0, 3), unordered(2, 5)}
    tours = [
        toured((es[0] - two) | three),
        toured((es[1] - three) | two),
        tuple(range(h)),
    ]
    for e, f in product(wrap_pairs(tours[0]), wrap_pairs(tours[1])):
        if set(e).isdisjoint(f) and not crossing(e, f):
            break
    else:
        raise RuntimeError("no independent noncrossing pair")
    L = [e, f]
    R = split_two(tours[:2], L)
    used = set().union(*(set(x) for x in L + R))
    x = next(i for i in range(h) if used.isdisjoint((i, (i + 1) % h, (i + 2) % h)))
    L.append((x, (x + 1) % h))
    R.append(((x + 1) % h, (x + 2) % h))
    for m in periods:
        edges = {}
        for u in range(m):
            for i, t in enumerate(tours, 1):
                for x, y in wrap_pairs(t):
                    edges[u, i, unordered(x, y)] = (u * h + x, u * h + y, i)
            for x in range(h):
                v = (u + 1) % m
                edges[u, 0, x] = (u * h + x, v * h + (x + (v == 0)) % h, 0)
        for u in range(m - 1):
            for j, (x, y) in enumerate(L if u % 2 == 0 else R, 1):
                for z in (x, y):
                    key = (u, 0, z)
                    a, b, c = edges[key]
                    _require(c == 0, "verification failed: c == 0")
                    edges[key] = (a, b, j)
                for v in (u, u + 1):
                    key = (v, j, unordered(x, y))
                    a, b, c = edges[key]
                    _require(c == j, "verification failed: c == j")
                    edges[key] = (a, b, 0)
        graph = Bundle.__new__(Bundle)
        graph.n, graph.w = m, h
        graph.ends = [(a, b) for a, b, c in edges.values()]
        graph.colours = [c for a, b, c in edges.values()]
        graph.check()


def dyck(length, need):
    r = len(need)
    c = sum(not b for b in need.values())
    tail = 6
    _require(c <= 5 and r - c <= 5, "verification failed: c <= 5 and r - c <= 5")
    _require(length % 2 == 0 and all(c <= i < length - tail for i in need), "verification failed: length % 2 == 0 and all(c <= i < length - tail for i in need)")
    balance = 0
    start = 0
    for i in sorted(need):
        balance += 1 if need[i] else -1
        start = max(start, -balance)
    word = [1] * start
    free = 1
    for i in range(start, length - tail):
        if i in need:
            word.append(need[i])
        else:
            word.append(free)
            free = 1 - free
    h = 2 * sum(word) - len(word)
    _require(0 <= h <= tail and (tail - h) % 2 == 0, "verification failed: 0 <= h <= tail and (tail - h) % 2 == 0")
    word.extend([0] * h + [1, 0] * ((tail - h) // 2))
    stack = []
    mates = {}
    for i, b in enumerate(word):
        if b:
            stack.append(i)
            _require(len(stack) <= max(c, r - c) + 1, "verification failed: len(stack) <= max(c, r - c) + 1")
        else:
            mates[stack.pop()] = i
    _require(not stack and word[0] and not word[-1], "verification failed: not stack and word[0] and not word[-1]")
    return mates


def three_even_plan(tours):
    """Place the caps by the two sign tests, returning tours in the root numbering.

    Each returned satellite starts with its cut. Coincident input orders use
    the cyclic runs and return None.
    """
    n = len(tours[0])
    edges = [set(unordered(a, b) for a, b in wrap_pairs(t)) for t in tours]
    if edges[0] == edges[1] == edges[2]:
        return None
    shared = any(a & b for a, b in combinations(edges, 2))
    for ri, si, ti in permutations(range(3)):
        root, first, second = (tours[z] for z in (ri, si, ti))
        positions = {v: i for i, v in enumerate(root)}
        if shared and not edges[ri] & edges[si]:
            continue
        for i, (a, b) in enumerate(wrap_pairs(first)):
            if (unordered(a, b) in edges[ri]) != shared:
                continue
            diff = abs(positions[a] - positions[b])
            if not shared and (diff if diff % 2 == 0 else n - diff) < 16:
                continue
            near = {root[(positions[v] + d) % n] for v in (a, b) for d in (-1, 0, 1)}
            for origin in range(n):
                pos = lambda v: (positions[v] - origin) % n
                safe = lambda v: 6 <= pos(v) < n - 8
                if not (safe(a) and safe(b)) or (
                    not shared and (pos(a) - pos(b)) % 2 == 0
                ):
                    continue
                for k, (c, d) in enumerate(wrap_pairs(second)):
                    if near.intersection((c, d)) or not (safe(c) and safe(d)):
                        continue
                    if unordered(c, d) in edges[ri]:
                        continue
                    return [
                        tuple(range(n)),
                        tuple(pos(v) for v in first[i:] + first[:i]),
                        tuple(pos(v) for v in second[k:] + second[:k]),
                    ]
    raise RuntimeError("cap-placement theorem failed for the supplied orders")


def cap_trace(n, w, q, mixed=False, reverse_seam=False, planned=None):
    """Trace the reduced-depth cap schedule, including the odd-base extra square."""
    rng = Random(n + w + q)
    root = tuple(range(n))
    pairs = [(17, 20), (37, 41)]
    if mixed:
        pairs[0] = (17, 21)
        pairs[1] = (37, 38)
    if reverse_seam:
        pairs[0] = (6, n - 10)
    tours = [root]
    for a, b in pairs:
        rest = [v for v in root if v not in (a, b)]
        rng.shuffle(rest)
        tours.append((a, b) + tuple(rest))
    if planned is not None:
        tours = planned
    odd = next((v for v in (25, 15, 5, 3) if w % v == 0), 1)
    shifts = rotated_shifts(n, w, [w, w, w if q == 3 else odd], rng)
    shifts[0] = [0] * (n - 1) + [2]
    g = Bundle(w, tours, shifts)
    omitted = {n - 2, n - 1}
    cap_bits = []
    for j in range(1, q + 1):
        t = tours[j - 1]
        k = n - 1 if j == 1 else 0
        u, v = t[k], t[(k + 1) % n]
        if j > 1:
            omitted.add(min(u, v))
        for h in range(w):
            g.colours[(j * n + k) * w + h] = 0
        cap_bits.append(((v, 0), (u, (1 - shifts[j - 1][k]) % 2)))

    def sw(j, k, h):
        t = tours[j - 1]
        a = (h + sum(shifts[j - 1][:k])) % w
        b = (a + shifts[j - 1][k]) % w
        g.square(j, t[k], t[(k + 1) % n], k, a, b)

    used = {u for pair in cap_bits for u, _ in pair}
    if (n - q - 1) % 2:
        if q == 3:
            links = [[] for _ in root]
            for pair in cap_bits:
                (u, _), (v, _) = pair
                links[u].append((v, 0))
                links[v].append((u, 0))
            for i in range(n - 1):
                if i not in omitted:
                    links[i].append((i + 1, 1))
                    links[i + 1].append((i, 1))
            sign = {0: 0}
            todo = [0]
            while todo:
                u = todo.pop()
                for v, diff in links[u]:
                    if v not in sign:
                        sign[v] = sign[u] ^ diff
                        todo.append(v)
                    _require(sign[v] == sign[u] ^ diff, "verification failed: sign[v] == sign[u] ^ diff")
            extra = next(
                i
                for i in sorted(omitted)
                if i != n - 1
                and sign[i] == sign[i + 1]
                and not (i in used and i + 1 in used and i != n - 2)
            )
            omitted.remove(extra)
        else:
            sw(3, 0, odd - 1)
            used.update(pairs[1])
            omitted.add(37)
    protected = set()
    chunks = []
    if q == 2:
        ell = 2 * max(1, w // 24)
        for h in range(0, odd - 1, ell):
            l = min(ell, odd - 1 - h)
            k = next(i for i in range(n - 2) if used.isdisjoint(tours[2][i : i + 3]))
            used.update(tours[2][k : k + 3])
            for i in range(k, k + 3):
                for d in range(l):
                    protected.add((tours[2][i], (h + d + sum(shifts[2][:i])) % w))
            chunks.append((k, h, l))
    use = [k for k in range(n) if k not in omitted]
    choices = []
    for flips in product((0, 1), repeat=q - 1):
        bits = {
            u: 1 ^ (bit ^ flip)
            for pair, flip in zip(cap_bits, (0,) + flips)
            for u, bit in pair
        }
        prescribed = {
            i: bits[u]
            for i, k in enumerate(use)
            for u in (k, k + 1)
            if u in bits and u not in (0, n - 1)
        }
        choices.append(
            (abs(2 * sum(prescribed.values()) - len(prescribed)), bits, prescribed)
        )
    _, cap, need = min(choices, key=lambda item: item[0])
    for j, pair in enumerate(cap_bits, 1):
        for u, _ in pair:
            for h in range(1 - cap[u], w, 2):
                g.colours[u * w + h] = j
    mates = dyck(len(use), need)
    stack = []
    for i, k in enumerate(use):
        if i in mates:
            end = use[mates[i]]
            allowed = [4 * len(stack) + 1] if q == 3 else range(1, w, 2)
            for p in allowed:
                support = {(p + d) % w for d in (-1, 0, 1, 2)}
                if any(support & rows for _, rows in stack):
                    continue
                if all(
                    g.colours[u * w + b] == 0 and (u, b) not in protected
                    for e, h in ((k, p), (end, p + 1))
                    for u in (e, e + 1)
                    for b in [h % w]
                ):
                    break
            else:
                raise RuntimeError("no free opening")
            stack.append((p, support))
        else:
            p = stack.pop()[0] + 1
        sw(1, k, p)
    _require(not stack, "verification failed: not stack")
    for k, h, l in chunks:
        before = g.colours[:]
        for side in (0, 1):
            g.colours = before[:]
            for d in range(l):
                sw(3, k + (d + side) % 2, h + d)
            if g.components(0) == 1:
                break
    g.check()


def circle_tours(h, steps):
    """Quartic decomposition on at most eleven positions for the bounded witnesses."""
    _require(h <= 11, "verification failed: h <= 11")
    edges = [{unordered(x, (x + s) % h) for x in range(h)} for s in steps]
    if all(gcd(h, s) == 1 for s in steps):
        return [tuple(i * s % h for i in range(h)) for s in steps]
    adj = [set() for _ in range(h)]
    for a, b in edges[0] | edges[1]:
        adj[a].add(b)
        adj[b].add(a)

    def visit(path):
        u = path[-1]
        if len(path) == h:
            if 0 in adj[u]:
                yield tuple(path)
        else:
            for v in sorted(adj[u] - set(path)):
                yield from visit(path + [v])

    for path in visit([0]):
        remaining = (edges[0] | edges[1]) - {
            unordered(a, b) for a, b in wrap_pairs(path)
        }
        other = one_tour(h, remaining)
        if other:
            return [path, other]
    raise RuntimeError("no quartic witness")


def one_tour(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    _require(all(len(row) == 2 for row in adj), "verification failed: all(len(row) == 2 for row in adj)")
    walk = [0, adj[0][0]]
    while walk[-1] != 0:
        a, b = walk[-2:]
        walk.append(next(y for y in adj[b] if y != a))
    return tuple(walk[:-1]) if len(walk) == n + 1 else None


def physical_stack(factors, m, L, R):
    """Trace the actual Cayley edges with vertex x=m*position+layer."""
    h = len(factors[0])
    buckets = [{unordered(v, (v + 1) % (m * h)) for v in range(m * h)}]
    for tour in factors:
        buckets.append(
            {
                unordered(m * a + u, m * b + u)
                for a, b in wrap_pairs(tour)
                for u in range(m)
            }
        )
    _require(sum(len(e) for e in buckets) == (len(factors) + 1) * m * h, "verification failed: sum(len(e) for e in buckets) == (len(factors) + 1) * m * h")
    _require(len(set.union(*buckets)) == (len(factors) + 1) * m * h, "verification failed: len(set.union(*buckets)) == (len(factors) + 1) * m * h")
    for u in range(m - 1):
        for j, (a, b) in enumerate(L if u % 2 == 0 else R, 1):
            vert = {unordered(m * x + u, m * x + u + 1) for x in (a, b)}
            horiz = {unordered(m * a + i, m * b + i) for i in (u, u + 1)}
            _require(vert <= buckets[0] and horiz <= buckets[j], "verification failed: vert <= buckets[0] and horiz <= buckets[j]")
            buckets[0].difference_update(vert)
            buckets[0].update(horiz)
            buckets[j].difference_update(horiz)
            buckets[j].update(vert)
    return [one_tour(m * h, b) for b in buckets]


def rainbow_pairs(tours):
    for e, f in product(*(wrap_pairs(t) for t in tours)):
        if set(e).isdisjoint(f):
            yield (e, f)


def nonboundary_unit_trace():
    # In seam coordinates C36, hold the 5-cycle and split the 9,13 quartic.
    # Scaling the four-position ring by 13 takes its outer step 1 to 13
    # and its inner step 9 to 9.
    pair = physical_stack([tuple(range(4))], 9, [(0, 1)], [(1, 2)])
    _require(all(pair), "verification failed: all(pair)")
    factors = [tuple(13 * v % 36 for v in tour) for tour in pair]
    factors.append(tuple(5 * v % 36 for v in range(36)))
    left = [(0, 23), (13, 4), (5, 10)]
    right = [(4, 27), (0, 13), (10, 15)]
    _require(all(physical_stack(factors, 4, left, right)), "verification failed: all(physical_stack(factors, 4, left, right))")


def finite_seam_cases():
    for h in range(19, 55):
        for d, e in combinations(range(2, (h + 1) // 2), 2):
            g = gcd(h, d, e)
            if (
                g > 1
                and h < 6 * e + 3
                and (h - 4 * (g - 1) < 19 or (g % 2 and h // g < 10))
            ):
                yield h, d, e, g


def small_seam_witness(h, d, e, g):
    k = h // g
    tours = circle_tours(k, (d // g, e // g))
    pairs = list(rainbow_pairs(tours))
    for lo in pairs:
        for hi in pairs:
            if any(unordered(*a) == unordered(*b) for a, b in zip(lo, hi)):
                continue
            inner = physical_stack(tours, g, lo, hi)
            if all(inner):
                break
        else:
            continue
        break
    else:
        raise RuntimeError("no inner schedule")
    _require(len(inner[0]) == h, "verification failed: len(inner[0]) == h")
    boundary = []
    for i, x in enumerate(inner[0]):
        y = inner[0][(i + 1) % h]
        if (x - y) % h in (1, h - 1):
            boundary.append((x, y, inner[0][(i + 2) % h]))
            boundary.append((y, x, inner[0][i - 1]))
    for lo2 in rainbow_pairs(inner[1:]):
        if crossing(*lo2):
            continue
        hi2 = split_two(inner[1:], lo2)
        occupied = set().union(*(set(edge) for edge in list(lo2) + hi2))
        path = next((p for p in boundary if occupied.isdisjoint(p)), None)
        if path:
            L = [path[:2]] + list(lo2)
            R = [path[1:]] + hi2
            all_edges = [unordered(*edge) for edge in L + R]
            _require(len(set(all_edges)) == 6
                and sum(crossing(a, b) for a, b in combinations(L, 2)) % 2 == 0, "verification failed: len(set(all_edges)) == 6                 and sum(crossing(a, b) for a, b in combinations(L, 2)) % 2 == 0")
            _require(all(physical_stack(inner, 4, L, R)), "verification failed: all(physical_stack(inner, 4, L, R))")
            return
    raise RuntimeError("no outer matching witness")


def pair_round_trace(n):
    steps = (21, 9, 35, 15)
    g = Bundle.__new__(Bundle)
    g.n, g.w = n, 1
    g.ends = [(v, (v + s) % n) for s in steps for v in range(n)]
    g.colours = [j for j in range(4) for v in range(n)]
    indices = [gcd(n, s) for s in steps]

    def switch(i, j, v):
        for x in (v, v + steps[j]):
            key = i * n + x % n
            _require(g.colours[key] == i, "verification failed: g.colours[key] == i")
            g.colours[key] = j
        for x in (v, v + steps[i]):
            key = j * n + x % n
            _require(g.colours[key] == j, "verification failed: g.colours[key] == j")
            g.colours[key] = i

    for i, j in ((0, 1), (2, 3)):
        z = gcd(indices[i], indices[j])
        _require(indices[i] // z == 7 and indices[j] // z == 3, "verification failed: indices[i] // z == 7 and indices[j] // z == 3")
        for c in range(z):
            for interface, height in enumerate((0, 1, 0, 1, 0, 1)):
                switch(i, j, c + interface * steps[j] + height * steps[i])
        indices[i] = indices[j] = z
        _require(g.components(i) == g.components(j) == z, "verification failed: g.components(i) == g.components(j) == z")

    def rect(i, j, v, spacing, delta):
        for shift in range(0, n, spacing):
            u = v + shift
            if all(
                g.colours[s * n + (u + a * steps[i] + b * steps[j]) % n] == s
                for s in (i, j)
                for a in range(2 + (s == j))
                for b in range(2 + (s == i))
            ):
                break
        else:
            raise RuntimeError("no clean translate")
        count = g.components(j)
        old = g.colours[:]
        for side in (0, 1):
            g.colours = old[:]
            for b in (0, 1):
                switch(i, j, u + (side ^ b) * steps[i] + b * steps[j])
            if g.components(j) == count + delta:
                return
        raise RuntimeError("no preserving rectangle")

    for i, j in ((0, 2), (1, 3), (0, 3), (1, 2)):
        a, b = indices[i], indices[j]
        aa, bb = gcd(a, steps[j]), gcd(b, steps[i])
        touched = set()
        for c in range(aa):
            label = c % bb
            u = next(
                c + t * steps[i] for t in range(b) if (c + t * steps[i]) % b == label
            )
            for k in range(0, a // aa - 1, 2):
                first = b > bb and label not in touched
                rect(i, j, u + k * steps[j], lcm(a, b), -2 if first else 0)
                if first:
                    touched.add(label)
        for c in range(bb):
            for k in range(2 if c in touched else 0, b // bb - 1, 2):
                rect(j, i, c + k * steps[i], lcm(a, b), 0)
        indices[i], indices[j] = aa, bb
        _require(g.components(i) == aa and g.components(j) == bb, "verification failed: g.components(i) == aa and g.components(j) == bb")
    g.check()


def mutual_pair_trace():
    # On C120 the pair (10,20) is nested; its exterior is (3,6).
    q, n = 10, 120
    layers = [{unordered(x, (x + s) % q) for x in range(q)} for s in (3, 6)]
    a = {unordered(0, 3), unordered(6, 9)}
    b = {unordered(0, 6), unordered(3, 9)}
    tours = [one_tour(q, (layers[0] - a) | b), one_tour(q, (layers[1] - b) | a)]
    sums = []
    for tour in tours:
        sums.append(
            sum(
                next(z for z in (3, -3, 6, -6) if (x + z - y) % q == 0)
                for x, y in wrap_pairs(tour)
            )
        )
    _require(sum(sums) % 20 == q * (3 + 6) % 20 == 10, "verification failed: sum(sums) % 20 == q * (3 + 6) % 20 == 10")
    j = next(j for j, v in enumerate(sums) if gcd(20, v) == 10)
    _require(gcd(n, 20, sums[j]) == 10 and gcd(n, 10, sums[1 - j]) == 10, "verification failed: gcd(n, 20, sums[j]) == 10 and gcd(n, 10, sums[1 - j]) == 10")


def unit_requests(h):
    for jumps in combinations(range(2, (h + 1) // 2), 3):
        if (
            h <= 18
            or gcd(h, *jumps) != 1
            or h >= 6 * max(jumps) + 3
            or h > 12 * (min(jumps) - 1) + 54
        ):
            continue
        idx = [gcd(h, d) for d in jumps]
        B = max(idx)
        if B == 1 or (all(v % 2 for v in idx) and h > 12 * B * B * (B - 1)):
            continue
        if any(
            idx[i] == 1
            and gcd(*[v for j, v in enumerate(idx) if j != i]) == 1
            and h > 4 * (d - 1) + 18
            for i, d in enumerate(jumps)
        ):
            continue
        yield jumps


def main(argv=None):
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--list-bases",
        action="store_true",
        help="print unresolved base certificate requests",
    )
    parser.add_argument(
        "--list-cyclic",
        action="store_true",
        help="print the odd circulant arithmetic envelope",
    )
    parser.add_argument(
        "--check-bases",
        metavar="JSONL",
        help="verify each supplied base witness and report outstanding keys",
    )
    parser.add_argument(
        "--unit-fibre",
        type=int,
        metavar="H",
        help="list even-period fibre triples left by the size and step tests",
    )
    args = parser.parse_args(argv)
    if args.unit_fibre is not None:
        for jumps in unit_requests(args.unit_fibre):
            print(args.unit_fibre, *jumps)
        return
    if args.list_bases:
        for n, shape, m in order_requests():
            print(n, shape, m)
        return
    if args.list_cyclic:
        for d, n in cyclic_remainder():
            print(n, *d)
        return
    if args.check_bases:
        requests = set(order_requests())
        done = set()
        with open(args.check_bases, encoding="utf-8") as stream:
            for line in stream:
                if not line.strip():
                    continue
                obj = json.loads(line)
                shape = tuple(obj["shape"])
                marks = tuple(obj["steps"])
                key = (prod(shape), shape, marks)
                _require(key in requests and key not in done, "verification failed: key in requests and key not in done")
                group = Group(shape)
                check_witness(group, marks, obj["tours"], obj["runs"])
                done.add(key)
        missing = len(requests - done)
        print(
            len(done),
            "base witnesses verified;",
            missing,
            "requests outstanding",
        )
        _require(missing == 0, f"{missing} odd base witness requests outstanding")
        return
    traced = traces()
    for n in (315, 630):
        pair_round_trace(n)
    mutual_pair_trace()
    for h in (19, 21, 23, 25, 27, 29, 31, 33, 35):
        path_obstruction(h)
    for h in (20, 26):
        seam_example(h, (2, 4, 8))
    nonboundary_unit_trace()
    small = list(finite_seam_cases())
    _require(len(small) == 57, "verification failed: len(small) == 57")
    for case in small:
        small_seam_witness(*case)
    for n, w, q in ((65, 28, 2), (66, 30, 2), (66, 20, 3), (65, 24, 3)):
        cap_trace(n, w, q)
    cap_trace(199, 24, 3, mixed=True)
    cap_trace(199, 24, 3, reverse_seam=True)
    n = 199
    steps = [tuple(i * d % n for i in range(n)) for d in (1, 2, 4)]
    cap_trace(n, 24, 3, planned=three_even_plan(steps))
    cap_trace(n, 24, 3, planned=three_even_plan([steps[0], steps[0], steps[1]]))
    _require(three_even_plan([steps[0]] * 3) is None, "verification failed: three_even_plan([steps[0]] * 3) is None")
    counts = Counter(n for n, _, _ in order_requests())
    arith = list(cyclic_remainder())
    tuple_count = len({d for d, n in arith})
    largest_order = max(n for d, n in arith)
    _require(uniform_cost_bound(37, True) == 7568 and uniform_cost_bound(27) == 15552, "verification failed: uniform_cost_bound(37, True) == 7568 and uniform_cost_bound(27) == 15552")
    _require(sum(counts.values()) == 2725, "verification failed: sum(counts.values()) == 2725")
    _require((tuple_count, len(arith), largest_order) == (815, 1818, 5049), "verification failed: (tuple_count, len(arith), largest_order) == (815, 1818, 5049)")
    _require(sum(counts[n] for n in (21, 25, 27)) == 139 and traced == 138, "verification failed: sum(counts[n] for n in (21, 25, 27)) == 139 and traced == 138")
    _require((5, 9, 13) not in set(unit_requests(36)), "verification failed: (5, 9, 13) not in set(unit_requests(36))")
    _require((5, 6, 7) in set(unit_requests(24)), "verification failed: (5, 6, 7) in set(unit_requests(24))")
    print("Even-width closure for w >= 28, N >= 199. Eight cap traces passed.")
    print(
        "Odd-order ceiling 15,552. All 32 bases at 9 and 15 verified;",
        traced,
        "bundle traces.",
    )
    print(
        "Seam-step unit stacks closed. All 57 small fibres and six even stack traces passed."
    )
    print(
        "Odd composite base-certificate requests:",
        sum(counts.values()),
        "on at most 75 vertices.",
    )
    print(
        "Odd circulant arithmetic envelope:",
        tuple_count,
        "tuples,",
        len(arith),
        "order/tuple pairs, maximum order",
        largest_order,
    )
    print("Odd-order, seam-step, and large-width bundle checks complete.")


if __name__ == "__main__":
    main()
