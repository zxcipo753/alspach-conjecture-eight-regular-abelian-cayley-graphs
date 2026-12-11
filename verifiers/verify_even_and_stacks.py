"""Physical occurrence checks for PASS5_EVEN_CLOSURE.md. Python 3.8+, stdlib."""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
import json
from math import gcd, prod
from random import Random

from verifiers.verify_odd_and_bundles import Bundle, crossing, rotated_shifts, wrap_pairs


def edge(u, v):
    return (u, v) if u < v else (v, u)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def adjacency(n, edges):
    adj = [[] for _ in range(n)]
    for k, (u, v) in enumerate(edges):
        require(0 <= u < n and 0 <= v < n and u != v, "bad physical endpoints")
        adj[u].append((v, k))
        adj[v].append((u, k))
    return adj


def circuits(n, adj, colours, c):
    seen = set()
    tours = []
    for s in range(n):
        if s in seen:
            continue
        tour = []
        u, previous = s, -1
        while u not in seen:
            seen.add(u)
            tour.append(u)
            incident = [(v, k) for v, k in adj[u] if colours[k] == c]
            require(len(incident) == 2, "factor degree differs from two")
            v, k = next(item for item in incident if item[1] != previous)
            u, previous = v, k
        require(u == s, "noncyclic component")
        tours.append(tour)
    return tours


def audit(n, edges, colours, number, expected):
    require(len(edges) == len(colours) == n * number, "wrong edge count")
    require(all(type(c) is int and 0 <= c < number for c in colours), "bad colour")
    require(Counter(map(lambda e: edge(*e), edges)) == Counter(expected),
            "physical edge multiset mismatch")
    adj = adjacency(n, edges)
    tours = [circuits(n, adj, colours, c) for c in range(number)]
    require(all(len(t) == 1 for t in tours), "disconnected Hamilton factor")
    return [t[0] for t in tours]


def factors(n, edges, number, initial, seed=15):
    """Deterministic witness search. Only the independently traced output is evidence."""
    adj = adjacency(n, edges)
    rng = Random(seed)
    best = initial[:]
    best_score = sum(len(circuits(n, adj, best, c)) for c in range(number))
    for attempt in range(12000):
        if best_score == number:
            return best
        if attempt % 100 == 0:
            colours, score = best[:], best_score
        red, blue = rng.sample(range(number), 2)
        paired = {}
        for u, incid in enumerate(adj):
            r = [i for _, i in incid if colours[i] == red]
            b = [i for _, i in incid if colours[i] == blue]
            if rng.randrange(2):
                b.reverse()
            for i, j in zip(r, b):
                paired[u, i], paired[u, j] = j, i
        first = rng.choice([i for i, c in enumerate(colours) if c == red])
        u, k = edges[first][0], first
        switched = []
        while True:
            switched.append(k)
            a, b = edges[k]
            u = a if u == b else b
            k = paired[u, k]
            if k == first:
                break
        before = sum(len(circuits(n, adj, colours, c)) for c in (red, blue))
        for i in switched:
            colours[i] = red + blue - colours[i]
        after = sum(len(circuits(n, adj, colours, c)) for c in (red, blue))
        if after <= before or rng.randrange(18) == 0:
            score += after - before
            if score < best_score:
                best, best_score = colours[:], score
        else:
            for i in switched:
                colours[i] = red + blue - colours[i]
    raise RuntimeError("witness search budget exhausted")


def cyclic_edges(h, steps):
    return [(i, (i + s) % h) for s in steps for i in range(h)]


def fibre_tours(h, steps):
    edges = cyclic_edges(h, steps)
    initial = [s for s in range(3) for _ in range(h)]
    colours = factors(h, edges, 3, initial)
    return audit(h, edges, colours, 3, [edge(*e) for e in edges])


def independent_even(tours):
    for chords in product(*(wrap_pairs(t) for t in tours)):
        if len(set(v for e in chords for v in e)) != 6:
            continue
        if sum(crossing(e, f) for e, f in combinations(chords, 2)) % 2 == 0:
            return tuple(edge(*q) for q in chords)
    return None


def clean_paths(tours, damaged):
    # The first path contains an end of the last colour's damaged edge.
    used = set()
    paths = []
    for j, tour in enumerate(tours):
        for i in range(len(tour)):
            p = tuple(tour[(i + k) % len(tour)] for k in range(3))
            if j == 0 and damaged[2][0] not in p:
                continue
            if used.isdisjoint(p) and damaged[j] not in (edge(*p[:2]), edge(*p[1:])):
                paths.append(p)
                used.update(p)
                break
        else:
            raise ValueError("clean two-edge path unavailable")
    return paths


def unit_trace(tours, m, steps=None, initial=None):
    h = len(tours[0])
    n = m * h
    edges = [(v, (v + 1) % n) for v in range(n)]
    colours = [0] * n
    for j, tour in enumerate(tours, 1):
        for a, b in wrap_pairs(tour):
            for i in range(m):
                edges.append((m * a + i, m * b + i))
                colours.append(j)
    lookup = {edge(*e): i for i, e in enumerate(edges)}
    require(len(lookup) == 4 * n, "stack is not simple")
    adj = adjacency(n, edges)

    def square(layer, j, chord):
        a, b = [m * x + layer for x in chord]
        ids = [lookup[edge(u, v)] for u, v in
               ((a, a + 1), (b, b + 1), (a, b), (a + 1, b + 1))]
        require([colours[k] for k in ids] == [0, 0, j, j], "used square edge")
        for k, c in zip(ids, (j, j, 0, 0)):
            colours[k] = c

    damaged = initial or independent_even(tours)
    require(damaged is not None, "missing rainbow matching")
    for j, chord in enumerate(damaged, 1):
        square(0, j, chord)
    require(len(circuits(n, adj, colours, 0)) == 1, "two-layer seam trace")
    for i in range(1, m - 1, 2):
        paths = clean_paths(tours, damaged)
        damaged = []
        for j, (a, b, c) in enumerate(paths, 1):
            saved = colours[:]
            for left, right in (((a, b), (b, c)), ((b, c), (a, b))):
                colours[:] = saved
                square(i, j, left)
                square(i + 1, j, right)
                if len(circuits(n, adj, colours, 0)) == 1:
                    damaged.append(edge(*right))
                    break
            else:
                raise ValueError("two-layer extension failed")
    expected = ([edge(*e) for e in cyclic_edges(n, [1] + [m*s for s in steps])]
                if steps else [edge(*e) for e in edges])
    return audit(n, edges, colours, 4, expected)


def runs_check(w, lengths, counts, closed, seed, unrelated):
    """Build the specified marking, including physical labels on coincident base edges."""
    rng = Random(seed)
    n = sum(lengths) + (0 if closed else 1)
    tours, runs = [], []
    first = 0
    for length in lengths:
        run = [i % n for i in range(first, first + length + 1)]
        first += length
        rest = [i for i in range(n) if i not in run]
        if unrelated:
            rng.shuffle(rest)
        tours.append(run + rest if unrelated else list(range(n)))
        runs.append(run)
    shifts = rotated_shifts(n, w, counts, rng)
    g = Bundle(w, tours, shifts)
    require(list(counts) == g.counts, "wrong lift counts")
    expected = [edge(u*w+x, u*w+(x+1) % w) for u in range(n) for x in range(w)]
    for t, ss in zip(tours, shifts):
        for (u, v), delta in zip(wrap_pairs(t), ss):
            expected.extend(edge(u*w+x, v*w+(x+delta) % w) for x in range(w))
    g.use_runs(runs)
    audit(n*w, g.ends, g.colours, 4, expected)


class Abelian:
    """Little-endian mixed radix. No multiplication table of quadratic size."""
    def __init__(self, shape):
        self.shape = tuple(shape)
        self.n = prod(shape)
        self.coords = [self.decode(x) for x in range(self.n)]

    def decode(self, x):
        row = []
        for m in self.shape:
            row.append(x % m)
            x //= m
        return tuple(row)

    def code(self, coord):
        x = 0
        for m, v in reversed(list(zip(self.shape, coord))):
            x = x * m + v % m
        return x

    def add(self, a, b):
        return self.code([x+y for x, y in zip(self.coords[a], self.coords[b])])

    def mul(self, k, a):
        return self.code([k*x for x in self.coords[a]])

    def span(self, steps):
        known = {0}
        todo = [0]
        while todo:
            u = todo.pop()
            for s in steps:
                v = self.add(u, s)
                if v not in known:
                    todo.append(v)
                    known.add(v)
        return known

    def physical(self, steps):
        es = [(x, self.add(x, s)) for s in steps for x in range(self.n)]
        require(len(set(edge(*e) for e in es)) == len(es), "parallel Cayley edge")
        return es


def quotient_patterns():
    """Unordered signed triples modulo Aut(Q), with 0 allowed."""
    for shape in ((2,), (4,), (2, 2), (8,), (2, 4), (2, 2, 2)):
        g = Abelian(shape)
        sign = [min(x, g.mul(-1, x)) for x in range(g.n)]
        possible = [[x for x in range(g.n) if g.mul(n, x) == 0] for n in shape]
        autos = []
        for images in product(*possible):
            if len(g.span(images)) != g.n:
                continue
            row = []
            for v in g.coords:
                x = 0
                for a, y in zip(v, images):
                    x = g.add(x, g.mul(a, y))
                row.append(sign[x])
            autos.append(row)
        from itertools import combinations_with_replacement
        for marks in combinations_with_replacement(sorted(set(sign)), 3):
            if len(g.span(marks)) != g.n:
                continue
            if min(tuple(sorted(a[x] for x in marks)) for a in autos) != marks:
                continue
            entries = (0,) + marks
            seen = {0}
            for _ in range(3):
                seen |= {j for j, s in enumerate(entries)
                         if any(g.mul(2, s) in g.span([entries[i]]) for i in seen)}
            if len(seen) == 4:
                yield shape, marks


def coefficients(g, steps, tours):
    dirs = {g.mul(k, s): (i, k) for i, s in enumerate(steps) for k in (1, -1)}
    matrix = []
    for p in tours:
        row = [0] * 4
        for x, y in wrap_pairs(p):
            j, sign = dirs[g.add(y, g.mul(-1, x))]
            row[j] += sign
        matrix.append(row)
    return matrix


def topo_representative(shape, marks):
    g = Abelian(shape + (11,))
    q = prod(shape)
    return g, [a + (i+1)*q for i, a in enumerate((0,) + marks)]


def direct_witness(g, steps, nonzero=False):
    es = g.physical(steps)
    natural = [i for i in range(4) for _ in range(g.n)]
    expected = [edge(x, g.add(x, s)) for x in range(g.n) for s in steps]
    for seed in range(15, 45):
        cs = factors(g.n, es, 4, natural, seed)
        tours = audit(g.n, es, cs, 4, expected)
        if not nonzero or all(any(row) for row in coefficients(g, steps, tours)):
            return tours
    raise ValueError("missing nonzero signed displacement")


def check_tours(g, steps, tours):
    require(type(tours) is list and len(tours) == 4, "four tours required")
    es = g.physical(steps)
    ids = {edge(*e): i for i, e in enumerate(es)}
    cs = [-1] * len(es)
    for j, tour in enumerate(tours):
        require(type(tour) is list and len(tour) == g.n
                and all(type(v) is int for v in tour)
                and sorted(tour) == list(range(g.n)), "bad vertex tour")
        for a, b in wrap_pairs(tour):
            k = ids[edge(a, b)]
            require(cs[k] == -1, "duplicate physical edge")
            cs[k] = j
    audit(g.n, es, cs, 4, ids.keys())
    require(all(any(v) for v in coefficients(g, steps, tours)),
            "zero signed displacement vector")


def lift_check(g, steps, tours, prime):
    matrix = coefficients(g, steps, tours)
    lambdas = next(l for l in product(range(1, prime), repeat=4)
                   if all(sum(a*b for a,b in zip(l,row)) % prime for row in matrix))
    big = Abelian(g.shape + (prime,))
    newsteps = [s + g.n*l for s, l in zip(steps, lambdas)]
    es = big.physical(newsteps)
    lookup = {edge(*e): i for i, e in enumerate(g.physical(steps))}
    base = [-1] * (4*g.n)
    for c, tour in enumerate(tours):
        for e in wrap_pairs(tour):
            base[lookup[edge(*e)]] = c
    cols = [base[j*g.n + v % g.n] for j in range(4) for v in range(big.n)]
    audit(big.n, es, cols, 4, [edge(v, big.add(v,s)) for s in newsteps for v in range(big.n)])


def layouts(allowed):
    pairings = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
    for arcs in product(allowed, repeat=4):
        for pairs in pairings:
            images = []
            for shift, sign in product(range(4), (1, -1)):
                perm = [(shift + sign*i) % 4 for i in range(4)]
                lengths = tuple(arcs[i if sign == 1 else (i-1) % 4] for i in perm)
                chords = tuple(sorted(edge(perm.index(a),perm.index(b)) for a,b in pairs))
                images.append((lengths, chords))
            if (arcs, pairs) == min(images):
                yield arcs, pairs


def cap_edges(w, arcs, pairs, shifts, eps, flips):
    n = sum(arcs)
    term = [0, arcs[0], sum(arcs[:2]), sum(arcs[:3])]
    bits = {}
    es = []
    for j, (a, b) in enumerate(pairs):
        u, v = term[a], term[b]
        k = shifts[j+1]
        bits[u] = flips[j]
        bits[v] = (flips[j] + 1 + k + eps[j]) % 2
        es.extend((u*w+x,v*w+(x+k) % w) for x in range(w))
    for u in range(n):
        es.extend((u*w+x,u*w+(x+1) % w) for x in range(w)
                  if u not in bits or x % 2 == bits[u])
    starts = []
    for u in range(n):
        starts.append(len(es))
        v = (u+1) % n
        k = 0 if v else shifts[0]
        es.extend((u*w+x,v*w+(x+k) % w) for x in range(w))
    cuts = [list(range(starts[u], starts[u]+w)) for u in range(n)]
    return es, cuts


def two_factor_search(n, edges, blocks, limit):
    """Binary edge CSP with forced degrees, premature-cycle and mixed-arc pruning."""
    adj = adjacency(n,edges)
    inc = [[i for _,i in a] for a in adj]
    es = [0] * len(edges)
    budget = [limit]

    def visit(todo):
        budget[0] -= 1
        if budget[0] < 0:
            return None
        while todo:
            u = todo.pop()
            row = inc[u]
            vals = [es[i] for i in row]
            for s in (1, -1):
                used = vals.count(s)
                if used > 2:
                    return
                if used == 2:
                    for i in row:
                        if not es[i]:
                            es[i] = -s
                            a,b = edges[i]
                            todo.add(a)
                            todo.add(b)
        for arc in blocks:
            if all(all(es[i] == 1 for i in cut) or all(es[i] == -1 for i in cut)
                   for cut in arc):
                return
        for s in (1,-1):
            parent = list(range(n))
            size = [1]*n
            def find(a):
                while parent[a] != a:
                    a = parent[a]
                return a
            for i, value in enumerate(es):
                if value != s:
                    continue
                a, b = edges[i]
                a, b = find(a),find(b)
                if a == b:
                    if size[a] != n:
                        return
                else:
                    parent[b] = a
                    size[a] += size[b]
        if 0 not in es:
            return [int(x == 1) for x in es]
        row = min((r for r in inc if any(es[i] == 0 for i in r)),
                  key=lambda r: sum(es[i] == 0 for i in r))
        i = next(i for i in row if not es[i])
        saved = es[:]
        for v in (1,-1):
            es[:] = saved
            es[i] = v
            ans = visit(set(edges[i]))
            if ans is not None:
                return ans
        return None

    # The colour names can be interchanged.
    es[0] = 1
    return visit(set(edges[0]))


def random_split(n, edges, blocks, rng, trials):
    # Random Euler circuits. Alternating positions give two spanning 2-factors.
    inc = [[] for _ in range(n)]
    for k, (a,b) in enumerate(edges):
        inc[a].append(k)
        inc[b].append(k)
    both = [a ^ b for a,b in edges]
    for _ in range(trials):
        order = [r[:] for r in inc]
        for row in order:
            rng.shuffle(row)
        seen = bytearray(len(edges))
        stack = [(0,-1)]
        euler = []
        while stack:
            u, via = stack[-1]
            row = order[u]
            while row and seen[row[-1]]:
                row.pop()
            if row:
                k = row.pop()
                seen[k] = 1
                stack.append((both[k] ^ u,k))
            else:
                stack.pop()
                if via >= 0:
                    euler.append(via)
        cs = [0]*len(edges)
        for k in euler[::2]:
            cs[k] = 1
        if any(all(len({cs[k] for k in cut}) == 1 for cut in arc) for arc in blocks):
            continue
        for c in (0,1):
            u, prev, count = 0, -1, 0
            while True:
                k = next(i for i in inc[u] if i != prev and cs[i] == c)
                u, prev, count = both[k] ^ u, k, count+1
                if not u:
                    break
            if count != n:
                break
        else:
            return cs
    return None


def compact_job(w, arcs, pairs, shifts, eps, budget=600):
    n = sum(arcs)
    rng = Random(771)
    for flips in ((0,0),(0,1)):
        edges, cuts = cap_edges(w,arcs,pairs,shifts,eps,flips)
        end = 0
        blocks = []
        for length in arcs:
            blocks.append(cuts[end:end+length])
            end += length
        need = [b for b in blocks if len(b) >= (4 if 4 in arcs else 2)]
        cs = random_split(n*w, edges, need, rng, 100)
        if cs is None:
            cs = two_factor_search(n*w,edges,need,budget)
        if cs is not None:
            audit(n*w,edges,cs,2,[edge(*e) for e in edges])
            mixed = [next(i for i,cut in enumerate(arc) if len({cs[k] for k in cut}) == 2) if len(arc) >= (4 if 4 in arcs else 2) else None
                     for arc in blocks]
            return flips, cs, mixed
    return None


def far_layouts():
    for arcs, pairs in layouts((1,2,3)):
        if all(n != 1 or edge(i,(i+1)%4) in pairs for i,n in enumerate(arcs)):
            yield arcs, pairs


def compressed_requests(w):
    for arcs, pairs in far_layouts():
        for shifts in product(range(w), repeat=3):
            if shifts > tuple(-x % w for x in shifts):
                continue
            for eps in product(range(2), repeat=2):
                yield (w, arcs, pairs, shifts, eps)


def index_two_join(g, left, right):
    H, J = (g.span(p) for p in (left,right))
    T = H & J
    require(len(H)*2 == len(J)*2 == g.n and H != J,"two distinct hyperplanes")

    def part(group, steps):
        verts = sorted(group)
        index = {v: i for i,v in enumerate(verts)}
        es = [(v,g.add(v,s)) for s in steps for v in verts]
        local = [(index[x],index[y]) for x,y in es]
        cs = factors(len(verts),local,2,[j for j in range(2) for _ in verts])
        audit(len(verts), local, cs, 2, [edge(*e) for e in local])
        by_edge = {edge(*e): c for e,c in zip(es,cs)}
        for s in steps:
            if s in T:
                continue
            for origin in (0,s):
                f = {edge(g.add(x,origin),g.add(y,origin)): c for (x,y),c in by_edge.items()}
                if len({f[edge(x,g.add(x,s))] for x in T}) == 2:
                    return s,f
        raise ValueError("no mixed matching in this quartic decomposition")

    s,F = part(H,left)
    t,G = part(J,right)
    es = g.physical(tuple(left)+tuple(right))
    ids = {edge(*e):i for i,e in enumerate(es)}
    cs = [-1]*len(es)
    for f,extra,base in ((F,t,0),(G,s,2)):
        for (x,y),c in f.items():
            for z in (0,extra):
                k = ids[edge(g.add(x,z),g.add(y,z))]
                require(cs[k] < 0,"pair overlap")
                cs[k] = c+base
    choices = {}
    for x in sorted(T):
        y,z = g.add(x,s),g.add(x,t)
        u = g.add(y,t)
        ks = [ids[edge(a,b)] for a,b in ((x,y),(z,u),(x,z),(y,u))]
        p,pp,q,qq = [cs[k] for k in ks]
        require(p == pp and q == qq,"unmatched square")
        choices[p,q] = ks
    p,q = next(k for k in choices if (1-k[0],5-k[1]) in choices)
    for v,w in ((p,q),(1-p,5-q)):
        for k in choices[v,w]:
            cs[k] = v+w-cs[k]
    audit(g.n,es,cs,4,[edge(x,g.add(x,u)) for x in range(g.n) for u in (*left,*right)])


def arrows(g, ds):
    return [[j for j,s in enumerate(ds) if i != j and g.mul(2,s) in g.span([ds[i]])]
            for i in range(4)]


def shape_three_trace():
    # C_(4p^2) x C_p, for p=5. The quotient is C_p^2 with outside basis.
    p = 5
    g = Abelian((4*p*p,p))
    q = Abelian((p,p))
    a,b,c,d = [g.code(v) for v in ((1,0),(1,1),(p,0),(2*p,0))]
    require(arrows(g,(a,b,c,d)) == [[2,3],[2,3],[3],[2]],"shape 3 expected")
    pr = [q.code((1,0)),q.code((1,1))]
    ed = q.physical(pr)
    cols = factors(q.n,ed,2,[j for j in range(2) for _ in range(q.n)])
    # Physically build the two rotation rings, then split each.
    base_col = {edge(*e):k for e,k in zip(ed,cols)}
    def image(v):
        x,y = g.coords[v]
        return q.code((x % p,y))
    raw = g.physical((a,b,c,d))
    ring = [base_col[edge(image(x),image(y))] for x,y in raw[:2*g.n]]
    ring += [0]*g.n + [1]*g.n
    final = [-1] * len(raw)
    for j,inner in enumerate((c,d)):
        ids = [k for k,r in enumerate(ring) if r == j]
        # Normalize the ring as N cyclic columns of <inner>, with one exterior order.
        H = g.span([inner])
        step_index = {g.mul(k,inner):k for k in range(len(H))}
        exterior = [raw[k] for k in ids if k < 2*g.n]
        byv = [[] for _ in range(g.n)]
        for x,y in exterior:
            byv[x].append(y)
            byv[y].append(x)
        quotient = {v:min(g.add(v,g.mul(i,inner)) for i in range(len(H))) for v in range(g.n)}
        reps = [0]
        prev_col = None
        while True:
            x = reps[-1]
            y = next(y for y in byv[x] if quotient[y] != prev_col)
            if quotient[y] == 0:
                break
            prev_col = quotient[x]
            reps.append(y)
        require(len(reps)*len(H) == g.n,"voltage lift did not span <inner>-cosets")
        delta = step_index[y]
        # Apply the open-run theorem to one exterior (odd count), or search a small
        # transverse quartic decomposition if the even-length path would be inadmissible.
        w,n = len(H),len(reps)
        ring_tours = [list(range(n))]
        bundle = Bundle(w,ring_tours,[[0]*(n-1)+[delta]])
        require(bundle.counts[0] % 2 == 1 or (n-1) % 2 == 1,"inadmissible run")
        bundle.block(1,list(range(n)))
        require(bundle.components(0) == bundle.components(1) == 1,"quartic ring")
        lookup = {edge(*raw[k]):k for k in ids}
        verts = [g.add(r,g.mul(h,inner)) for r in reps for h in range(w)]
        for (x,y),v in zip(bundle.ends,bundle.colours):
            final[lookup[edge(verts[x],verts[y])]] = 2*j+v
    audit(g.n,raw,final,4,[edge(x,g.add(x,s)) for x in range(g.n) for s in (a,b,c,d)])


def labels(w, arcs, pairs, shifts, eps, flips):
    n = sum(arcs)
    ends = [0,arcs[0],sum(arcs[:2]),sum(arcs[:3])]
    bits = {}
    for j,(a,b) in enumerate(pairs):
        bits[ends[a]] = flips[j]
        bits[ends[b]] = (flips[j]+shifts[j+1]+1+eps[j]) % 2
    return ([("chord",j,x) for j in range(2) for x in range(w)] +
            [("fibre",u,x) for u in range(n) for x in range(w)
             if u not in bits or x % 2 == bits[u]] +
            [("root",u,x) for u in range(n) for x in range(w)])


def full_cap_trace(job, flips, cs):
    w,arcs,pairs,shifts,eps = job
    n = sum(arcs)
    endpoints = [0,arcs[0],sum(arcs[:2]),sum(arcs[:3])]
    reduced = dict(zip(labels(*job,flips),cs))
    ends = {}
    orders,vols = [list(range(n))], [[0]*(n-1)+[shifts[0]]]
    for j,(a,b) in enumerate(pairs):
        u,v = endpoints[a],endpoints[b]
        ends[u] = ends[v] = j+2
        rest = [y for y in range(n) if y not in (u,v)]
        rng = Random(971+j+n)
        rng.shuffle(rest)
        orders.append([u,v]+rest)
        row = [shifts[j+1]]+[rng.randrange(w) for _ in range(n-2)]
        row.append((eps[j]-sum(row)) % w)
        vols.append(row)
    bundle = Bundle(w,orders,vols)
    pos = 0
    for u in range(n):
        for x in range(w):
            bundle.colours[pos] = reduced.get(("fibre",u,x),ends.get(u,-1))
            pos += 1
    for i in range(n):
        for x in range(w):
            bundle.colours[pos] = reduced["root",i,x]
            pos += 1
    for j in range(2):
        for i in range(n):
            for x in range(w):
                bundle.colours[pos] = reduced["chord",j,x] if i == 0 else j+2
                pos += 1
    expected = [edge(u*w+x,u*w+(x+1)%w) for u in range(n) for x in range(w)]
    for t,row in zip(orders,vols):
        for (u,v),k in zip(wrap_pairs(t),row):
            expected.extend(edge(u*w+x,v*w+(x+k)%w) for x in range(w))
    audit(n*w,bundle.ends,bundle.colours,4,expected)


def check_cap(job, flips, cs, expand=False):
    w,arcs,pairs,shifts,eps = job
    es,cuts = cap_edges(*job,flips)
    audit(sum(arcs)*w,es,cs,2,[edge(*e) for e in es])
    start = 0
    sites = []
    for length in arcs:
        if length >= (4 if 4 in arcs else 2):
            matches = [j for j in range(start,start+length)
                       if len({cs[k] for k in cuts[j]}) == 2]
            require(matches,"no mixed interface on an extensible arc")
            sites.append(matches[0])
        start += length
    full_cap_trace(job,flips,cs)
    if expand and sites:
        old = dict(zip(labels(*job,flips),cs))
        # Insert two columns at one actual mixed cut of every extensible arc.
        new_arcs = tuple(a+2 if a >= (4 if 4 in arcs else 2) else a for a in arcs)
        new_job = (w,new_arcs,pairs,shifts,eps)
        revised = {}
        for (t,i,x),v in old.items():
            j = i if t == "chord" else i+2*sum(s<i for s in sites)
            revised[t,j,x] = v
            if t == "root" and i in sites:
                after = old[t,i,(x+1)%w]
                revised[t,j+1,x] = after
                revised[t,j+2,x] = v
                revised["fibre",j+1,x] = revised["fibre",j+2,x] = 1-after
        new_cs = [revised[key] for key in labels(*new_job,flips)]
        full_cap_trace(new_job,flips,new_cs)


def eight_keys():
    return product(range(4),(1,3))


def eight_word(key):
    u,v = key
    if u%2==0:
        x = 2+u//2
        return ([[0,22,7,20,4,18,x,16],[1,9,11,13,6,12,10,8],
                 [14,21,5,19,5-x,17,15,23]],[[0,1,6],[6,7,5],[5,4,3,2]])
    x = 4+int(u!=v)
    return ([[0,17,2,19,x,21,7,15],[1,9,11,13,6,12,10,8],
             [16,3,18,9-x,20,23,14,22]],[[1,0,7],[7,6,4],[4,5,2,3]])


def eight_base(u,v):
    pairs,carry = [],[]
    for delta,jump in ((1,0),(0,1),(v,1)):
        for x in range(8):
            j,i = divmod(x,2)
            t = i+delta+((j+jump)//4)*u
            pairs.append((x,2*((j+jump)%4)+t%2))
            carry.append(t//2)
    return pairs,carry


def eight_external(key, trails, runs):
    pairs,carry = eight_base(*key)
    require(type(trails) is list and len(trails)==3 and
            all(type(t) is list and len(t)==8 for t in trails), "three eight-edge tours required")
    require(all(type(i) is int for t in trails for i in t) and
            sorted(i for t in trails for i in t)==list(range(24)), "wrong quotient occurrences")
    require(type(runs) is list and len(runs)==3 and
            all(type(q) is list and all(type(v) is int for v in q) for q in runs) and
            list(map(len,runs))==[3,3,4], "need marked runs of lengths 2,2,3")
    colours = [-1]*24
    orders,signs = [],[]
    for j,t in enumerate(trails):
        order = []
        for k,e in enumerate(t):
            p = set(pairs[t[k-1]]) & set(pairs[e])
            require(len(p)==1,"edge sequence fails at a vertex")
            order.append(p.pop())
            colours[e] = j
        require(sorted(order)==list(range(8)), "not a spanning quotient tour")
        direction = [1 if pairs[e][0]==order[k] else -1 for k,e in enumerate(t)]
        require(sum(carry[e]*sg for e,sg in zip(t,direction))%2==int(j<2),
                "wrong marked voltage parity")
        require(any(all(order[(start+d*k)%8]==x for k,x in enumerate(runs[j]))
                    for start,d in product(range(8),(1,-1))),"run is not on its tour")
        orders.append(order)
        signs.append(direction)
    require(runs[0][-1]==runs[1][0] and runs[1][-1]==runs[2][0] and
            sorted(runs[0]+runs[1][1:]+runs[2][1:])==list(range(8)), "not a spanning path")
    audit(8,pairs,colours,3,[edge(*e) for e in pairs])
    return orders,signs


def eight_lift(w,u,v,z,m):
    rel = (u%4,v%4)
    trails,runs = eight_word(rel)
    orders,signs = eight_external(rel,trails,runs)
    pairs,carry = eight_base(u,v)
    width = m*(w//2)
    unit = pow(z//2,-1,w//2)
    shifts = [[carry[e]*sg*m*unit%width for e,sg in zip(t,d)] for t,d in zip(trails,signs)]
    g = Bundle(width,orders,shifts)
    g.use_runs(runs)
    def physical(x):
        layer,x = divmod(x,4*w)
        j,i = divmod(x,w)
        return (2*j+i%2)*width+layer+m*((i//2)*unit%(w//2))
    expected=[edge(physical(x),physical(y)) for x,y in exceptional_graph((w,u,v,0,z,m))]
    audit(4*w*m,g.ends,g.colours,4,expected)


def eight_checks():
    for u,v in eight_keys():
        eight_lift(8,u,v,6 if v==3 else 2,3+(u%2)*2)
    eight_lift(6,5,3,4,5)
    eight_lift(16,2,1,2,5)
    # Only a has zero outdegree, and the repeated lifts generate the same subgroup.
    w,m = 8,5
    n = 4*w*m
    es = exceptional_graph((w,2,2,0,2,m))
    steps = [[v for u,v in es[j*n:(j+1)*n]] for j in range(4)]
    groups = []
    for step in steps:
        group = set()
        x = 0
        while x not in group:
            group.add(x)
            x = step[x]
        groups.append(group)
    zero = [i for i,g in enumerate(groups) if
            all(s[s[0]] not in g for j,s in enumerate(steps) if j!=i)]
    require(zero==[0] and groups[1]==groups[2], "exceptional-only root example")
    cs = factors(n,es,4,[j for j in range(4) for _ in range(n)])
    audit(n,es,cs,4,[edge(*e) for e in es])



def exceptional_count(w):
    phi = sum(gcd(k,w//2)==1 for k in range(w//2))
    return w*(w-1)*(4*w-1)-w*(w//2)*phi


def exceptional_requests(w):
    for u,v,r,z in product(range(w),range(1,w),range(4),range(w)):
        if r==0 and gcd(w,z)==2 and v%2==1:
            continue
        if r or z:
            yield (w,u,v,r,z,3+r%2)


def exceptional_graph(key, extra=0):
    w,u,v,r,z,m = key
    m += extra
    n = 4*w*m
    # Generator order in the edge arrays is a,b,b+v*a,d.
    def advance(x, dh, dp, dl):
        layer, base = divmod(x,4*w)
        p,h = divmod(base,w)
        wraps,layer = divmod(layer+dl,m)
        carry,p = divmod(p+dp+wraps*r,4)
        return (4*layer+p)*w+(h+dh+wraps*z+carry*u)%w
    steps = [(1,0,0),(0,1,0),(v,1,0),(0,0,1)]
    return [(x,advance(x,*s)) for s in steps for x in range(n)]


def check_exceptional(key,tours):
    w,u,v,r,z,m = key
    h,n = 4*w,4*w*m
    es = exceptional_graph(key)
    ids = {edge(*e):i for i,e in enumerate(es)}
    require(len(ids)==4*n,"parallel upstairs edge")
    require(type(tours) is list and len(tours)==4,"four tours required")
    cs = [-1]*len(es)
    for j,t in enumerate(tours):
        require(type(t) is list and len(t)==n and all(type(v) is int for v in t)
                and sorted(t)==list(range(n)),"bad exceptional tour")
        for a,b in wrap_pairs(t):
            k = ids[edge(a,b)]
            require(cs[k] < 0,"reused exceptional edge")
            cs[k] = j
    audit(n,es,cs,4,ids.keys())
    inside = [[[] for _ in range(h)] for _ in range(4)]
    inc,out = [[0]*h for _ in range(4)],[[0]*h for _ in range(4)]
    for (a,b),c in zip(es,cs):
        if a<h and b<h:
            inside[c][a].append(b)
            inside[c][b].append(a)
        elif a<h:
            out[c][a] += 1
        elif b<h:
            inc[c][b] += 1
    for c in range(4):
        unseen = set(range(h))
        while unseen:
            first = unseen.pop()
            comp,todo = [first],[first]
            while todo:
                for b in inside[c][todo.pop()]:
                    if b in unseen:
                        unseen.remove(b)
                        comp.append(b)
                        todo.append(b)
            require(sum(inc[c][x] for x in comp)==sum(out[c][x] for x in comp)==1,
                    "layer zero is not transverse")


def cap_key(job):
    w,a,p,s,e=job
    return {"w":w,"arcs":list(a),"pairs":[list(q) for q in p],
            "shifts":list(s),"eps":list(e)}


def topo_key(key):
    shape,marks=key
    return {"shape":list(shape),"marks":list(marks)}


def ex_key(key):
    return dict(zip(("w","u","v","r","z","m"),key))


def compact_catalogue(w):
    yield from (j for j in compressed_requests(w) if j[1].count(1) < 2)


def quotient_reduce(key, x, y, z):
    h,k,l,b,c,d = key
    q,z = divmod(z,l)
    y += q*d
    v,y = divmod(y,k)
    return ((x+q*c+v*b) % h,y,z)


def base_keys(lo,hi,marked=True):
    # Relations h*x=0, k*y=b*x, l*z=c*x+d*y in the ordered quotient.
    for n in range(lo,hi+1):
        for h in range(3,n+1):
            if n%h:
                continue
            for k in range(1,n//h+1):
                if n%(h*k):
                    continue
                l = n//(h*k)
                for b in range(h//2+1):
                    oy = k*h//gcd(h,b)
                    if not 3 <= oy <= h:
                        continue
                    for d in range(k):
                        dk = gcd(d,k)
                        for c in range(h):
                            powers = k//dk*c + d//dk*b
                            oz = l * (k//dk) * (h//gcd(h,powers))
                            if not 3 <= oz <= oy:
                                continue
                            # Select a sign of z by its l-fold multiple in <x,y>.
                            neg_d = (-d) % k
                            neg_c = (-c + ((-d)//k)*b) % h
                            if (d,c) > (neg_d,neg_c):
                                continue
                            if k == l == 1 and oy == oz and b > c:
                                continue
                            key = (h,k,l,b,c,d)
                            if marked:
                                if h == n and b == c == 1:
                                    continue
                                # A negative repeated root has a doubled order-four step.
                                if n%4 == 0 and 4 in (h,oy,oz) and negative_base(key):
                                    continue
                            yield key


def base_steps(key):
    return [quotient_reduce(key,*v) for v in ((1,0,0),(0,1,0),(0,0,1))]


def type_pairs(key):
    ds = base_steps(key)
    return [min(s,quotient_reduce(key,*[-a for a in s])) for s in ds]


def negative_base(key):
    ds = type_pairs(key)
    if len(set(ds)) != 2:
        return False
    x = next(s for s in ds if ds.count(s)==2)
    if quotient_reduce(key,*[4*i for i in x]) != (0,0,0):
        return False
    n = prod(key[:3])
    m = n//4
    y = next(s for s in ds if s!=x)
    seam = quotient_reduce(key,*[m*i for i in y])
    r = next(r for r in range(4) if quotient_reduce(key,*[r*i for i in x])==seam)
    return m>=3 and (m-r)%2==1


def check_mark(key,tours,runs):
    h,k,l,b,c,d = key
    n = h*k*l
    require(type(tours) is list and len(tours)==3 and type(runs) is list and len(runs)==3,
            "three tours and runs required")
    expected = []
    for dz in ((1,0,0),(0,1,0),(0,0,1)):
        for v in range(n):
            x,y,z = v%h,(v//h)%k,v//(h*k)
            i,j,t = quotient_reduce(key,x+dz[0],y+dz[1],z+dz[2])
            expected.append(edge(v,i+h*(j+k*t)))
    actual = []
    whole = []
    for t,r in zip(tours,runs):
        require(type(t) is list and len(t)==n and all(type(v) is int for v in t)
                and sorted(t)==list(range(n)),"invalid base tour")
        require(type(r) is list and len(r)>=4 and len(r)%2==0
                and all(type(v) is int for v in r) and len(set(r))==len(r),"invalid odd run")
        start = t.index(r[0])
        require(any(all(r[i]==t[(start+sign*i)%n] for i in range(len(r)))
                    for sign in (1,-1)),"run not contiguous in its assigned tour")
        actual.extend(edge(a,b) for a,b in wrap_pairs(t))
        if whole:
            require(whole[-1]==r[0],"run junction")
            whole.extend(r[1:])
        else:
            whole.extend(r)
    if n%2:
        require(whole[-1]==whole[0],"run cycle does not close")
        whole.pop()
    require(sorted(whole)==list(range(n)) and Counter(actual)==Counter(expected),
            "spanning marking or physical base multiplicities failed")


def extension_step(key, w, coeff, v, j):
    h,k,l,b,c,d = key
    v,t = divmod(v,w)
    v,x = divmod(v,h)
    z,y = divmod(v,k)
    t += (j==0)
    x += (j==1)
    y += (j==2)
    z += (j==3)
    q,z = divmod(z,l)
    x,y,t = x+q*c,y+q*d,t+q*coeff[2]
    q,y = divmod(y,k)
    x,t = x+q*b,t+q*coeff[1]
    q,x = divmod(x,h)
    return (((z*k+y)*h+x)*w+(t+q*coeff[0])%w)


def direct_keys(w):
    for key in base_keys(3,12,False):
        ds = type_pairs(key)
        for coeff in product(range(w),repeat=3):
            if len(set(ds))<3:
                vals = [extension_step(key,w,coeff,0,j) for j in range(1,4)]
                if (len(set(vals))<3 or any(extension_step(key,w,coeff,vals[i],j+1)==0
                        for i,j in combinations(range(3),2))):
                    continue
            yield (key,w,coeff)


def check_direct(key,tours):
    rel,w,coeff=key
    n = prod(rel[:3])*w
    es = [(v,extension_step(rel,w,coeff,v,j)) for j in range(4) for v in range(n)]
    require(len(set(map(lambda e:edge(*e),es)))==len(es),"non-simple direct graph")
    require(type(tours) is list and len(tours)==4,"four direct tours required")
    actual = []
    for t in tours:
        require(type(t) is list and len(t)==n and all(type(v) is int for v in t)
                and sorted(t)==list(range(n)),"bad direct tour")
        actual.extend(edge(*e) for e in wrap_pairs(t))
    require(Counter(actual)==Counter(edge(*e) for e in es),"wrong direct edge multiset")


def direct_count(w):
    total = 0
    for key in base_keys(3,12,False):
        types = len(set(type_pairs(key)))
        total += (w*(w-1)*(w-2),w*w*(w-1),w**3)[types-1]
    return total


def mark_search(key, tries=120):
    h,k,l,b,c,d=key
    n=h*k*l
    es=[]
    for s in ((1,0,0),(0,1,0),(0,0,1)):
        for u in range(n):
            i,j,t=quotient_reduce(key,u%h+s[0],u//h%k+s[1],u//(h*k)+s[2])
            es.append((u,i+h*(j+k*t)))
    adj=adjacency(n,es)
    total=n if n%2 else n-1
    natural=[j for j in range(3) for _ in range(n)]
    rng=Random(471)
    for attempt in range(tries):
        cs=factors(n,es,3,natural,attempt+19)
        ts=[circuits(n,adj,cs,j)[0] for j in range(3)]
        for t in permutations(ts):
            for a in range(3,total-5,2):
                for b in range(3,total-a-2,2):
                    lengths=(a,b,total-a-b)
                    coords=[{v:i for i,v in enumerate(o)} for o in t]
                    for start in range(n):
                        for signs in product((1,-1),repeat=3):
                            u=start
                            runs=[]
                            seen={u}
                            for j,(d,sgn) in enumerate(zip(lengths,signs)):
                                run=[t[j][(coords[j][u]+sgn*i)%n] for i in range(d+1)]
                                nextseen=set(run[1:])
                                if j==2 and n%2:
                                    if run[-1]!=start:break
                                    nextseen.discard(start)
                                if nextseen & seen:break
                                seen.update(nextseen)
                                runs.append(run)
                                u=run[-1]
                            if len(runs)==3 and len(seen)==n:
                                check_mark(key,list(t),runs)
                                return list(t),runs
        # If the natural factors already span, the search would return them
        # unchanged on every restart. Random alternating-circuit trades in all
        # branches supply a new degree-two starting partition.
        c1,c2=rng.sample(range(3),2)
        paired={}
        for u,inc in enumerate(adj):
            ab=[[i for _,i in inc if cs[i]==c] for c in (c1,c2)]
            if rng.randrange(2):ab[1].reverse()
            for i,j in zip(*ab):
                paired[u,i],paired[u,j]=j,i
        i0=next(i for i,v in enumerate(cs) if v==c1)
        u,i=es[i0][0],i0
        while True:
            cs[i]=c1+c2-cs[i]
            x,y=es[i];u=x^y^u;i=paired[u,i]
            if i==i0:break
        natural=cs
    return None


def cap_manifest(w):
    for job in compact_catalogue(w):
        _,a,p,s,e=job
        if w==6 and a==(1,2,2,2) and p==((0,1),(2,3)) and s in ((1,0,0),(3,0,0)) and e==(1,1):
            for mask in range(1,8):
                yield (w,(1,)+tuple(4 if mask & (1<<i) else 2 for i in range(3)),p,s,e)
        else:
            yield job


def circuit_digits(n, es, colours=None, code=0):
    """Encode or decode a certificate using only the degree-two constraints."""
    inc=adjacency(n,es)
    cs=[-1]*len(es)
    digits=[]
    for row in inc:
        unknown=[i for _,i in row if cs[i]<0]
        need=2-sum(cs[i]==1 for _,i in row)
        require(0<=need<=len(unknown),"invalid certificate prefix")
        choices=list(combinations(unknown,need))
        if colours is not None:
            take=tuple(i for i in unknown if colours[i]==1)
            digits.append((choices.index(take),len(choices)))
        else:
            code,k=divmod(code,len(choices))
            take=choices[k]
        for i in unknown:
            cs[i]=int(i in take)
    if colours is None:
        require(code==0,"trailing certificate digit")
        return cs
    require(cs==colours,"degree encoding mismatch")
    z=0
    for k,radix in reversed(digits):
        z=z*radix+k
    return z


def archived_caps(w):
    import base64
    import zlib
    table=zlib.decompress(base64.b85decode(CAP_DATA[w]))
    pos=0
    for job in cap_manifest(w):
        length=table[pos]
        pos+=1
        z=int.from_bytes(table[pos:pos+length],"little")
        pos+=length
        flips=(0,z%2)
        es,_=cap_edges(*job,flips)
        cs=circuit_digits(sum(job[1])*w,es,code=z//2)
        yield job,flips,cs
    require(pos==len(table),"wrong certificate archive length")


def mirror_check(key,tours):
    check_exceptional(key,tours)
    w,u,v,r,z,m=key
    h,n=4*w,4*w*m
    es=exceptional_graph(key)
    ids={edge(*e):k for k,e in enumerate(es)}
    cs=[-1]*len(es)
    for j,t in enumerate(tours):
        for a,b in wrap_pairs(t):
            cs[ids[edge(a,b)]]=j
    enlarged=exceptional_graph(key,2)
    nn=n+2*h
    new=[]
    # Replace layer 0 by three copies. Keep the old seam translation at entry.
    # The 0/1 interface repeats the outgoing word, the 1/2 interface the incoming word.
    source_by_target={y:x for (x,y) in es[3*n:] if y<h}
    for j in range(4):
        for vtx in range(nn):
            layer,x=divmod(vtx,h)
            if j!=3:
                source=x if layer<=2 else (layer-2)*h+x
            elif layer==1:
                source=source_by_target[x]
            elif layer<=2:
                source=x
            else:
                source=(layer-2)*h+x
            new.append(cs[j*n+source])
    audit(nn,enlarged,new,4,[edge(*e) for e in exceptional_graph(key,2)])


def terminal_matching(tours, p):
    """The leaf-chord argument, with two actual paths and a third actual edge."""
    h=len(tours[0])
    for j in (1,2):
        tour=tours[j]
        for ix in range(h):
            b=tuple(tour[(ix+k)%h] for k in range(3))
            for i in range(h):
                a=(i,(i+p)%h,(i+2*p)%h)
                used=set(a)|set(b)
                if len(used)!=6 or not crossing((a[0],a[2]),(b[0],b[2])):
                    continue
                third=next(q for q in wrap_pairs(tours[3-j]) if used.isdisjoint(q))
                for u,v in product((a[:2],a[1:]),(b[:2],b[1:])):
                    chords=[None]*3
                    chords[0],chords[j],chords[3-j]=u,v,third
                    if sum(crossing(s,t) for s,t in combinations(chords,2))%2==0:
                        return [edge(*q) for q in chords]
    raise ValueError("no terminal matching")


def two_interface_trace(tours, steps):
    """One square on the true seam and two on the straight interface, at m=2."""
    h=len(tours[0])
    n=2*h
    es=cyclic_edges(n,[1]+[2*x for x in steps])
    ids={edge(*e):i for i,e in enumerate(es)}
    cs=[-1]*len(es)
    for i in range(n):
        cs[i]=0
    for c,tour in enumerate(tours,1):
        for u,v in wrap_pairs(tour):
            for j in (0,1):
                cs[ids[edge(2*u+j,2*v+j)]]=c
    for chords in product(*(wrap_pairs(t) for t in tours)):
        cut=[(2*a+(j==0),2*b+(j==0)) for j,(a,b) in enumerate(chords)]
        if len(set(i for q in cut for i in q))!=6:
            continue
        if sum(crossing(q,r) for q,r in combinations(cut,2))%2:
            continue
        moves=[]
        for j,(a,b) in enumerate(cut,1):
            e=(edge(a,b),edge((a+1)%n,(b+1)%n))
            if any(k not in ids or cs[ids[k]]!=j for k in e):
                break
            moves.append((j,a,b,ids[e[0]],ids[e[1]]))
        if len(moves)==3:
            for c,a,b,i,k in moves:
                require(cs[a]==cs[b]==0 and cs[i]==cs[k]==c,"seam collision")
                cs[a]=cs[b]=c
                cs[i]=cs[k]=0
            audit(n,es,cs,4,[edge(*e) for e in cyclic_edges(n,[1]+[2*x for x in steps])])
            return
    raise ValueError("no mixed-interface example")


def small_seam_census(h):
    """All seam-labelled triples at the first two feasible fibre orders, up to colour order."""
    pairs = list(combinations(range(h),2))
    bits = {e:1<<i for i,e in enumerate(pairs)}
    full = (1<<len(pairs))-1
    tours = {}
    for t in permutations(range(1,h)):
        if t[0]<t[-1]:
            order = (0,)+t
            tours[sum(bits[edge(*e)] for e in wrap_pairs(order))] = order

    def pairings(vertices):
        if not vertices:
            yield ()
            return
        first = vertices[0]
        for j in range(1,len(vertices)):
            for rest in pairings(vertices[1:j]+vertices[j+1:]):
                yield ((first,vertices[j]),)+rest

    orbits = {}
    if h==7:
        orbits[0] = 1
    else:
        require(h==8,"census implemented for orders 7 and 8")
        for absent in pairings(tuple(range(h))):
            orbit = {sum(bits[edge((v*sign+k)%h,(u*sign+k)%h)] for u,v in absent)
                     for sign in (1,-1) for k in range(h)}
            orbits[min(orbit)] = len(orbit)
    total = representatives = 0
    for missing,size in sorted(orbits.items()):
        candidates = sorted(t for t in tours if not (t&missing))
        allowed = full^missing
        count = 0
        for j,x in enumerate(candidates):
            for y in candidates[j+1:]:
                if x&y: continue
                z = allowed^x^y
                if z<=y or z not in tours: continue
                triple = [tours[t] for t in (x,y,z)]
                L = independent_even(triple)
                require(L is not None,"independent even matching fails on small seam")
                if count==0:
                    unit_trace(triple,2,initial=L)
                count+=1
        total += size*count
        representatives += count
    return len(orbits),representatives,total



def unit_checks():
    examples=[(19,(1,8,9)),(24,(5,6,7)),(48,(11,12,13)),(20,(4,5,6)),
              (21,(4,5,6)),(22,(4,5,6)),(27,(6,7,8)),(34,(7,8,9)),
              (32,(9,10,15)),(31,(12,13,14)),(44,(3,4,5))]
    for h,ds in examples:
        t=fibre_tours(h,ds)
        for m in (2,4,8):
            unit_trace(t,m,ds)
    for h,x in ((24,6),(48,12)):
        p=x-1
        es=cyclic_edges(h,(x,x+1))
        cs=factors(h,es,2,[0]*h+[1]*h)
        t=[[i*p % h for i in range(h)]]+audit(h,es,cs,2,[edge(*e) for e in es])
        two_interface_trace(t,(p,x,x+1))
        L=terminal_matching(t,p)
        unit_trace(t,6,(p,x,x+1),L)
    two_interface_trace([[j*s%19 for j in range(19)] for s in (1,8,9)],(1,8,9))
    rng=Random(548)
    for h in (19,20,23,32):
        for _ in range(8):
            tours=[]
            used=set()
            for j in range(3):
                while True:
                    t=list(range(h))
                    rng.shuffle(t)
                    es=set(edge(*q) for q in wrap_pairs(t))
                    if es.isdisjoint(used):
                        used.update(es)
                        tours.append(t)
                        break
            unit_trace(tours,6)
    # Matchings of six ends. Check connectivity independently of the crossing formula.
    def match(points):
        if not points:
            yield []
            return
        a=points[0]
        for j,b in enumerate(points[1:],1):
            for m in match(points[1:j]+points[j+1:]):
                yield [(a,b)]+m
    seen=Counter()
    for L in match(list(range(6))):
        S=[((a+1)%6,(b+1)%6) for a,b in L]
        ncomp=len(circuits(6,adjacency(6,L+S),[0]*6,0))
        cross=sum(crossing(e,f) for e,f in combinations(L,2))
        require((ncomp==1)==(cross%2==0),"crossing identity")
        seen[cross]+=1
    require([seen[i] for i in range(4)]==[5,6,3,1],"wrong matching counts")


def exceptional_algebra():
    # All three roots have index four in their inner subgroup for this example.
    g=Abelian((4,4,3))
    a,b,c,d=[g.code(s) for s in ((1,0,0),(0,1,0),(1,1,0),(0,0,1))]
    require(arrows(g,(a,b,c,d))==[[],[],[],[]],"four zero roots expected")
    for s in (a,b,c):
        require(g.n//len(g.span([s]))==12,"exceptional base order")
    require(len(g.span((a,b)))==len(g.span((a,c)))==len(g.span((b,c)))==16,
            "exceptional inner subgroup")
    require(g.n//len(g.span([d]))==16,"fourth root quotient")
    direct_witness(g,(a,b,c,d))


def small_mark_decision(key):
    """Exhaust unordered Hamilton vertex-tour multisets for the small marking test."""
    h,k,l=key[:3]
    n=h*k*l
    mult=Counter()
    for s in ((1,0,0),(0,1,0),(0,0,1)):
        for v in range(n):
            x,y,z=quotient_reduce(key,v%h+s[0],v//h%k+s[1],v//(h*k)+s[2])
            mult[edge(v,x+h*(y+k*z))]+=1
    ids={e:i for i,e in enumerate(mult)}
    adj=[sorted(b for b in range(n) if edge(a,b) in ids) for a in range(n)]
    found={}
    def visit(t,used,mask):
        u=t[-1]
        if len(t)==n:
            if 0 in adj[u] and t[1]<u:
                found[mask | 1<<ids[edge(u,0)]]=t
            return
        for v in adj[u]:
            if not used>>v&1:
                visit(t+[v],used|1<<v, mask | 1<<ids[edge(u,v)])
    visit([0],1,0)
    if tuple(key)==(12,1,1,5,3,0):
        # This graph is K6,6, so every spanning path is equivalent to 0,...,11.
        require(all(len(row)==6 and all((v^u)&1 for v in row)
                    for u,row in enumerate(adj)), "K6,6 symmetry reduction")
        for lengths in ((3,3,5),(3,5,3),(5,3,3)):
            begin=0
            cuts=[]
            for size in lengths:
                cuts.append(sum(1<<ids[edge(v,v+1)] for v in range(begin,begin+size)))
                begin+=size
            required=cuts[lengths.index(5)]
            used=cuts[0]|cuts[1]|cuts[2]
            require(all((t&used)!=required for t in found),"long run extends")
        return len(found),0,None
    mask_all=sum(1<<i for i in ids.values())
    two=sum(1<<ids[e] for e in ids if mult[e]>=2)
    three=sum(1<<ids[e] for e in ids if mult[e]>=3)
    all_vertices=(1<<n)-1
    lengths=[(a,b,total-a-b) for total in [n-(n%2==0)]
             for a in range(3,total-5,2) for b in range(3,total-a-2,2)]
    options={}
    def pieces(mask,length,start):
        key0=mask,length,start
        if key0 not in options:
            tor=found[mask]
            ix=tor.index(start)
            pairs=[]
            for sgn in (1,-1):
                run=[tor[(ix+sgn*q)%n] for q in range(length+1)]
                pairs.append((run,run[-1],sum(1<<v for v in run[1:])))
            options[key0]=pairs
        return options[key0]

    def marking(masks):
        for order in permutations(masks):
            x,y,z=order
            for a,b,c in lengths:
                for start in range(n):
                    bit=1<<start
                    for ra,v,A in pieces(x,a,start):
                        for rb,t,B in pieces(y,b,v):
                            if B & (A|bit):
                                continue
                            used=A|B|bit
                            for rc,end,C in pieces(z,c,t):
                                if (n%2 and (end!=start or (C&used)!=bit)) or (n%2==0 and C&used):
                                    continue
                                if (used|C)==all_vertices:
                                    tours=[found[q] for q in order]
                                    runs=[ra,rb,rc]
                                    check_mark(key,tours,runs)
                                    return tours,runs
        return None
    masks=sorted(found)
    count=0
    for i,A in enumerate(masks):
        for B in masks[i:]:
            shared=A&B
            if shared & ~two:continue
            # Multiplicity 3 needs to be in both, and multiplicity 2 in at least one.
            if three & ~shared or two & ~(A|B):continue
            C=(mask_all ^ two ^ three) ^ A ^ B
            if C<B or C not in found:continue
            count+=1
            ans=marking((A,B,C))
            if ans:return len(masks),count,ans
    return len(masks),count,None


def json_line(row):
    return json.dumps(row,sort_keys=True,separators=(",",":"),allow_nan=False)


def no_duplicate_fields(items):
    record={}
    for k,v in items:
        require(k not in record,"duplicate JSON field")
        record[k]=v
    return record


def run_catalogue(keys,key_object,fields,verify,filename=None):
    if filename is None:
        for key in keys:
            print(json_line(key_object(key)))
        return
    count=0
    with open(filename,encoding="utf-8") as stream:
        for key in keys:
            line=stream.readline()
            require(line,"missing record after %d certificates"%count)
            row=json.loads(line,object_pairs_hook=no_duplicate_fields)
            request=key_object(key)
            require(type(row) is dict and set(row)==set(request)|set(fields),"wrong fields")
            require(json_line({k:row[k] for k in request})==json_line(request),
                    "wrong, duplicated, or out-of-order request at row %d"%(count+1))
            verify(key,*(row[k] for k in fields))
            count+=1
        require(stream.readline()=="","unexpected trailing record")
    print("%d certificates verified; 0 requests outstanding in this catalogue"%count)


def caps_external(key,flips,word):
    w,arcs,*_=key
    require(type(flips) is list and len(flips)==2 and
            all(type(x) is int and x in (0,1) for x in flips),"two cap bits required")
    require(type(word) is str and len(word)==2*w*sum(arcs) and
            set(word)<={"0","1"},"bad occurrence-colour word")
    check_cap(key,flips,list(map(int,word)))


def topo_external(key,tours):
    g,steps=topo_representative(*key)
    check_tours(g,steps,tours)


def width_value(w):
    value=int(w)
    if value not in range(4,27,2):
        raise argparse.ArgumentTypeError("choose an even width from 4 through 26")
    return value


def parity_trace_index_two():
    g=Abelian((2,11))
    for cross in (2,3):
        marks=((0,1),(0,2),(1,3),(1,4)) if cross==2 else ((0,1),(1,2),(1,3),(1,4))
        ds=[g.code(v) for v in marks]
        raw=g.physical(ds)
        byedge={edge(*e):i for i,e in enumerate(raw)}
        crossing_steps=ds[-cross:]
        matches=[[byedge[edge(v,g.add(v,g.mul(sign,s)))] for v in range(0,g.n,2)]
                 for s in crossing_steps for sign in (1,-1)]
        final=[-1]*len(raw)
        if cross==3:
            # Each of the first two pairs gives one spanning digon lift.
            for c in range(2):
                for k in matches[2*c]+matches[2*c+1]: final[k]=c
            ids=[k for k in range(len(raw)) if final[k]<0]
            cs=factors(g.n,[raw[k] for k in ids],2,[0 if k<g.n else 1 for k in ids])
            for k,v in zip(ids,cs): final[k]=2+v
        else:
            for c in range(2):
                group=matches[2*c]+matches[2*c+1]+list(range(c*g.n,(c+1)*g.n))
                cs=factors(g.n,[raw[k] for k in group],2,[0]*g.n+[1]*g.n)
                for k,v in zip(group,cs): final[k]=2*c+v
        audit(g.n,raw,final,4,[edge(v,g.add(v,s)) for v in range(g.n) for s in ds])


def diagonal_trace():
    # Pair (p,2p) and (c,c+tau), where p has order 16 and tau=8p.
    g=Abelian((16,8))
    p,c=g.code((1,0)),g.code((0,1))
    ds=(p,g.mul(2,p),c,g.add(c,g.mul(8,p)))
    require(arrows(g,ds)==[[1],[0],[3],[2]],"diagonal common-rotation shape")
    qe=cyclic_edges(8,(1,2))
    qc=factors(8,qe,2,[0]*8+[1]*8)
    qid={edge(*e):k for k,e in enumerate(qe)}
    raw=g.physical(ds)
    ring=[]
    initial=[]
    for j in range(4):
        for u in range(g.n):
            v=g.add(u,ds[j])
            x,y=g.coords[u]
            if j<2:
                k=qid[edge(x%8,g.coords[v][0]%8)]
                ring.append(qc[k])
                initial.append(1)
            else:
                first=(j==3) if y==0 else (j==2)
                ring.append(0 if first else 1)
                initial.append(0)
    final=[-1]*len(raw)
    for choice in (0,1):
        ks=[i for i,c in enumerate(ring) if c==choice]
        es=[raw[i] for i in ks]
        before=[initial[i] for i in ks]
        require(len(circuits(g.n,adjacency(g.n,es),before,0))==8,"one inner tour per fibre")
        cs=factors(g.n,es,2,before)
        for i,c in zip(ks,cs):final[i]=2*choice+c
    audit(g.n,raw,final,4,[edge(v,g.add(v,s)) for v in range(g.n) for s in ds])


def nested_rotation_obstruction():
    for n,d in ((8,2),(20,6),(28,10),(36,14)):
        raw=cyclic_edges(n,(1,d))
        ids={edge(*e):i for i,e in enumerate(raw)}
        for signs in product((1,-1),repeat=2):
            cs=[-1]*len(raw)
            a,b=signs
            for j,(tour,moves) in enumerate((((0,1,3,2),(1,a*d,-1,b*d)),
                                              ((0,3,1,2),(-1,a*d,1,-b*d)))):
                for r,inc in zip(tour,moves):
                    for v in range(r,n,4):
                        k=ids[edge(v,(v+inc)%n)]
                        require(cs[k]==-1,"shared diagonal occurrence")
                        cs[k]=j
            require(-1 not in cs,"omitted nested-fibre edge")
            comps=[len(circuits(n,adjacency(n,raw),cs,j)) for j in (0,1)]
            require(sorted(comps)==[1,n//4],"nested rotational obstruction")


# Each digit colours one positive occurrence, with the doubled rung listed first.
GRID_WORDS = {
    (3,3,0,0): '012121012002210201100201120121102201222010001112220120',
    (3,3,0,1): '100202011001011002012110012022221001221201102212220121',
    (3,3,1,1): '100121101012101021100210200210012002222120121201222210',
    (3,4,0,0): '102121102010102010212101100001102102221102001201220212211120100022222120',
    (3,4,0,1): '101001100101010221012002012210022210120020100121221022212101021112222210',
    (3,4,1,0): '100121010201211201022002012001102112201201111101221202020120010022222210',
    (4,3,1,1): '100210121012212010200210011222012200120110211222221020100101012122121000',
    (4,4,0,0): '100110102102021201122112011210011022100110111100201001222010220122210222010220001201021022022122',
    (4,4,0,1): '010210121020211210200210012002211012200112110001021112210120112022010212202020201211010222121200',
    (4,4,1,1): '102101201010012120121221011220201000211010222010112002100211011222211202220201011000102022202211',
}


def grid_edges(key):
    r,s,alpha,beta = key
    n = 2*r*s
    edges = []
    for direction in range(3):
        for v in range(n):
            j,i = divmod(v//2,r)
            k = v%2
            if direction == 0:
                k ^= 1
            elif direction == 1:
                i = (i+1)%r
                k ^= alpha if i==0 else 0
            else:
                j = (j+1)%s
                k ^= beta if j==0 else 0
            edges.append((v,2*(r*j+i)+k))
    return edges


def grid_plane(key, edges, colours, axis):
    r,s,alpha,beta = key
    n = 2*r*s
    site = (lambda v:v//2%r) if axis==1 else (lambda v:v//(2*r))
    plane = [v for v in range(n) if site(v)==0]
    for colour in range(3):
        internal = {v:[] for v in plane}
        incoming, outgoing = set(),set()
        for i,((u,v),c) in enumerate(zip(edges,colours)):
            if c != colour:
                continue
            if i//n == axis:
                if v in internal:
                    incoming.add(v)
                if u in internal:
                    outgoing.add(u)
            elif u in internal:
                internal[u].append(v)
                internal[v].append(u)
        unseen = set(plane)
        while unseen:
            component = {unseen.pop()}
            todo = list(component)
            while todo:
                fresh = unseen.intersection(internal[todo.pop()])
                unseen.difference_update(fresh)
                component.update(fresh)
                todo.extend(fresh)
            require(len(incoming & component)==len(outgoing & component)==1,
                    "grid plane has a nontransverse component")


def grid_external(key, word):
    r,s,alpha,beta = key
    n = 2*r*s
    require(type(word) is str and len(word)==3*n and set(word)<={'0','1','2'},
            "invalid grid occurrence word")
    colours = list(map(int,word))
    es = grid_edges(key)
    audit(n,es,colours,3,[edge(*e) for e in es])
    grid_plane(key,es,colours,1)
    grid_plane(key,es,colours,2)
    for k in range(2):
        require(colours[2*n+k]==colours[2*n+2*r*(s-1)+(k^beta)]==2,
                "grid intersection lacks a straight second-axis strand")
        require(colours[n+k]==colours[n+2*(r-1)+((1-k)^alpha)],
                "grid intersection is not transverse along the first axis")
    require({colours[0],colours[1]}=={colours[n],colours[n+1]}=={0,1},
            "wrong doubled-rung colours")


def expand_grid(key, colours, axis, extra):
    """Insert an even number of reflected copies of plane zero, keeping both seams."""
    r,s,alpha,beta = key
    n = 2*r*s
    R,S = r+(extra if axis==1 else 0),s+(extra if axis==2 else 0)
    new = []
    require(extra>=0 and extra%2==0, "even insertion required")
    for direction in range(3):
        for j,i,k in product(range(S),range(R),range(2)):
            pos = i if axis==1 else j
            old = max(0,pos-extra)
            x,y = (old,j) if axis==1 else (i,old)
            if direction==axis and pos<=extra and pos%2:
                if axis==1:
                    x,k = r-1,k^alpha
                else:
                    y,k = s-1,k^beta
            new.append(colours[direction*n+2*(r*y+x)+k])
    return (R,S,alpha,beta),new


# Two-square caps and the residual quartic on explicit width-four octic lifts.
GRID_LIFTS = {
    (3,3,0,0): (0, '5f1e24e2c37a75321e664ecb71f9b40c448d'),
    (3,3,0,1): (0, '34854ad51ac524a88dd2d4bd7e6b1bfb824d'),
    (3,3,1,1): (0, '6a6848c284d7a2a2176f4d82fd8c7d1e4bbd'),
    (3,4,0,0): (0, '6b0595a5bb59d7ac69c5339cc230bc79ec19829363e163c6'),
    (3,4,0,1): (0, '930cca99a4e3b3d384cc99c3369666f363f9cc0c693c9333'),
    (3,4,1,0): (0, '6d531115856a9785a955d933b8777b2c4e4d68b1ed788247'),
    (4,3,1,1): (0, '7d6cc944ec9c585955cc33033c37d9ccc3b636299f4133c6'),
    (4,4,0,0): (1, 'caa19500355aa34424546add6d15ee671ff42b2d8be91b24db8121ddedded718'),
    (4,4,0,1): (1, '5ddf64da7b6d6d955c8997d9eac55a14262cb7421187e64d221e782d3128b788'),
    (4,4,1,1): (0, 'dd669697ab69452b35573a89a857450d3824478b722861bd84bbb73ebe24744b'),
    (5,5,0,0): (0, '20e4ce4ea4f1b194eb2c66cc54a98caea5b2739d5d73a5bbd666993c3b8bcc123cc2ddc3c5a9995a028e469aa3f6717144e4'),
}


def grid_octic(key, base_colours, flip, residual):
    """Lift the actual two capped satellite tours above a doubled-rung quotient."""
    r,s,alpha,beta = key
    base = grid_edges(key)
    n = 2*r*s
    w = 4
    turns = (2*r+alpha,2*s+beta)
    volts = []
    for i,(u,v) in enumerate(base):
        j,x = divmod(u//2,r)
        inc = (1, turns[0] if x==r-1 else 0, turns[1] if j==s-1 else 0)[i//n]
        volts.append((u%2+inc)//2)
    raw = [(u*w+h,u*w+(h+1)%w) for u in range(n) for h in range(w)]
    for (u,v),inc in zip(base,volts):
        raw.extend((u*w+h,v*w+(h+inc)%w) for h in range(w))
    adj = adjacency(n,base)
    orders, walk_edges, total = [],[],[]
    for c in range(3):
        order,trail = [],[]
        u,previous = 0,-1
        for _ in range(n):
            order.append(u)
            v,i = next((v,i) for v,i in adj[u] if i!=previous and base_colours[i]==c)
            trail.append((i,1 if base[i][0]==u else -1))
            u,previous = v,i
        require(u==0 and len(set(order))==n, "grid base factor is not Hamiltonian")
        orders.append(order)
        walk_edges.append(trail)
        total.append(sum(sign*volts[i] for i,sign in trail))
    root = orders[0]
    root_sides = {edge(*e) for e in wrap_pairs(root)}
    first = next(a for a in walk_edges[1] if edge(*base[a[0]]) not in root_sides)
    touched = set(base[first[0]])
    forbidden = set(touched)
    for q,u in enumerate(root):
        if u in touched:
            forbidden.update((root[q-1],root[(q+1)%n]))
    second = next(b for b in walk_edges[2] if forbidden.isdisjoint(base[b[0]]))
    selected = {i for i,sign in (first,second)}
    entries = []
    for k,(u,v) in enumerate(raw):
        if k<n*w:
            entries.append(-1)
        else:
            i = k//w-n
            c = base_colours[i]
            entries.append(c+1 if c and i not in selected else -1)
    def id8(i,j,h):
        return (2*(r*j+i)+(h%8)%2)*w+(h%8)//2
    labelled = []
    for j,i,h in product(range(s),range(r),range(8)):
        u = id8(i,j,h)
        dest = (id8(i,j,h+1),id8(i,j,h+2),
                id8((i+1)%r,j,h+(turns[0] if i==r-1 else 0)),
                id8(i,(j+1)%s,h+(turns[1] if j==s-1 else 0)))
        labelled.extend(edge(u,v) for v in dest)
    require(type(flip) is int and flip in (0,1), "invalid cap phase")
    cs = entries[:]
    for j,(i,sign) in enumerate((first,second)):
        u,v = base[i]
        start = flip if j else 0
        end = (start+1+volts[i]-sign*total[j+1])%2
        for column,bit in ((u,start),(v,end)):
            for h in range(bit,w,2):
                cs[column*w+h] = 2+j
    free = [k for k,c in enumerate(cs) if c<0]
    require(type(residual) is str and len(residual)*4==len(free)
            and set(residual)<=set("0123456789abcdef"), "invalid grid residual")
    word = format(int(residual,16),"0%db"%len(free))
    for k,c in zip(free,word):
        cs[k] = int(c)
    return audit(n*w,raw,cs,4,labelled)


def grid_lift_external(key, flip, residual):
    if key in GRID_WORDS:
        colours = list(map(int,GRID_WORDS[key]))
    else:
        require(key==(5,5,0,0), "unknown grid lift")
        seed = (3,3,0,0)
        new,cols = expand_grid(seed,list(map(int,GRID_WORDS[seed])),1,2)
        _,colours = expand_grid(new,cols,2,2)
    return grid_octic(key,colours,flip,residual)


def grid_checks():
    for key,word in GRID_WORDS.items():
        grid_external(key,word)
        cols = list(map(int,word))
        for x,y in ((2,0),(0,2),(4,6)):
            new,first = expand_grid(key,cols,1,x)
            grid_plane(new,grid_edges(new),first,2)
            new,second = expand_grid(new,first,2,y)
            es = grid_edges(new)
            audit(2*new[0]*new[1],es,second,3,[edge(*e) for e in es])
    classes = {tuple(sorted(((r%2,a),(s%2,b)))) for r,s,a,b in GRID_WORDS}
    require(len(classes)==len(GRID_WORDS)==10, "incomplete grid parity and seam catalogue")
    for key,(flip,residual) in GRID_LIFTS.items():
        grid_lift_external(key,flip,residual)



def structural_checks():
    topo=list(quotient_patterns())
    require(len(topo)==13,"wrong topology count")
    for key in topo:
        g,steps=topo_representative(*key)
        tours=direct_witness(g,steps,True)
        check_tours(g,steps,tours)
        lift_check(g,steps,tours,89)
    grid_checks()
    eight_checks()
    parity_trace_index_two()
    diagonal_trace()
    nested_rotation_obstruction()
    g=Abelian((16,8))
    a,c=g.code((1,0)),g.code((1,1))
    b,d=g.mul(2,a),g.mul(2,c)
    require(arrows(g,(a,b,c,d))==[[1],[0],[3],[2]],"not shape 2")
    index_two_join(g,(a,d),(b,c))
    g=Abelian((8,8,2))
    a,b,c,d=[g.code(v) for v in ((1,0,0),(1,0,1),(0,1,0),(0,1,1))]
    require(arrows(g,(a,b,c,d))==[[1],[0],[3],[2]],"not shape 2")
    index_two_join(g,(a,c),(b,d))
    shape_three_trace()
    g=Abelian((8,3,3))
    a,b,c,d=[g.code(v) for v in ((2,1,0),(2,0,1),(1,0,0),(2,0,0))]
    require(arrows(g,(a,b,c,d))==[[2,3],[2,3],[3],[2]],"unexpected shape")
    require(g.span([a,b]) & g.span([c])==g.span([d]),"wrong exterior intersection")
    direct_witness(g,(a,b,c,d))
    g=Abelian((8,9,3))
    a,b,c,d=[g.code(v) for v in ((2,1,0),(2,1,1),(1,0,0),(2,0,0))]
    require(arrows(g,(a,b,c,d))==[[2,3],[2,3],[3],[2]],"wrong sheared shape")
    require(g.span([a,b]) & g.span([c])==g.span([d]),"wrong sheared intersection")
    require(len(g.span([a,c]) & g.span([b,c]))==24,"wrong quotient-axis intersection")
    direct_witness(g,(a,b,c,d))
    exceptional_algebra()
    mirror_check(*TRANSVERSE)


def lift_small_mark(rel,tours,runs,w,counts,seed):
    n=prod(rel[:3])
    tours=list(tours)
    runs=[r[:] for r in runs]
    counts=list(counts)
    if n%2 and any(t%2 for t in counts):
        i=next(i for i,t in enumerate(counts) if t%2)
        tours=tours[i:]+tours[:i]
        runs=runs[i:]+runs[:i]
        counts=counts[i:]+counts[:i]
        runs[0]=runs[0][1:]
    shifts=rotated_shifts(n,w,counts,Random(seed))
    g=Bundle(w,tours,shifts)
    g.use_runs(runs)
    expected=[edge(w*i+t,w*i+(t+1)%w) for i in range(n) for t in range(w)]
    for tour,row in zip(tours,shifts):
        for (a,b),k in zip(wrap_pairs(tour),row):
            expected.extend(edge(a*w+t,b*w+(t+k)%w) for t in range(w))
    audit(n*w,g.ends,g.colours,4,expected)


def verify_runs():
    z=0
    for w in range(4,27,2):
        odd=next((i for i in range(3,w+1,2) if w%i==0),1)
        for counts in ((odd,1,1),(w,odd,1),(w,2,odd),(w,2,w)):
            for unrelated in (False,True):
                runs_check(w,(3,3,3),counts,False,w+z,unrelated)
                z+=1
                if all(t%2==0 for t in counts):
                    runs_check(w,(3,3,5),counts,True,w+z,unrelated)
                    z+=1
        runs_check(w,(1,1,3),(1,2,w),False,w+z,True)
        z+=1
    return z


def mark_as_dict(key):
    return {"relations":list(key)}


def direct_as_dict(key):
    rel,w,coeff=key
    return {"relations":list(rel),"w":w,"coeff":list(coeff)}


def default_checks():
    unit_checks()
    require(small_seam_census(7)==(1,960,960), "order-seven seam census")
    require(small_seam_census(8)==(17,47872,295680), "order-eight seam census")
    print("Independent even matchings for all 960 order-seven and 295680 order-eight triples.")
    print("Unit stacks: 70 physical decompositions, including 32 arbitrary fibre triples.",
          flush=True)
    structural_checks()
    print("13 rooted quotient topologies and prime lifts; both index-two joins, "
          "two-source examples, 10 rectangular grids and their octic lifts, and the exceptional mirror checked.",flush=True)
    print("Eight marked order-eight quotients and ten actual exceptional-root lifts checked.",flush=True)
    print("%d physical spanning-run bundles checked."%verify_runs(),flush=True)
    for rel,n,c in SMALL_NEGATIVE:
        n0,c0,ans=small_mark_decision(tuple(rel))
        require((n0,c0,ans)==(n,c,None),"negative marking census mismatch")
    for rel,t,r in SMALL_MARKS:
        check_mark(tuple(rel),t,r)
        for w,counts in ((4,(4,2,4)),(6,(6,3,2)),(10,(5,2,1))):
            lift_small_mark(rel,t,r,w,counts,w+sum(rel))
    pos_keys={tuple(rel) for rel,_,_ in SMALL_MARKS}
    neg_keys={tuple(rel) for rel,_,_ in SMALL_NEGATIVE}
    all_keys=set(base_keys(9,12))
    require(len(pos_keys)==len(SMALL_MARKS) and len(neg_keys)==len(SMALL_NEGATIVE)
            and pos_keys.isdisjoint(neg_keys) and (pos_keys|neg_keys)==all_keys,
            "incomplete or overlapping small marking census")
    print("%d positive small markings and %d exhaustive negative marking tests."%
          (len(SMALL_MARKS),len(SMALL_NEGATIVE)),flush=True)
    for w in (4,6,8):
        n=0
        for job,flips,cs in archived_caps(w):
            check_cap(job,flips,cs,expand=n%157==0 or 4 in job[1])
            n+=1
        require(n==42*(w**3+8)+(12 if w==6 else 0),"wrong compact count")
        print("Width %d: %d compact four-Hamilton decompositions checked."%(w,n),flush=True)
    require(sum(1 for _ in base_keys(13,198))==405290,"marked catalogue count")
    require(sum(1 for _ in direct_keys(4))==direct_count(4)==4384,"direct enumeration")
    require(sum(exceptional_count(w) for w in range(4,27,2))==237828 and
            all(sum(1 for _ in exceptional_requests(w))==exceptional_count(w)
                for w in range(4,27,2)), "exceptional catalogue count")
    print("All even-order structural, unit-stack, and compact-width checks passed.")


def main(argv=None):
    parser=argparse.ArgumentParser(description=__doc__)
    opts=parser.add_mutually_exclusive_group()
    for s in ("topologies","grids","grid-lifts","eight","marked","small-marks"):
        opts.add_argument("--list-"+s,action="store_true")
        opts.add_argument("--check-"+s,metavar="FILE")
    for s in ("compressed","exceptional","direct"):
        opts.add_argument("--list-"+s,metavar="W",type=width_value)
        opts.add_argument("--check-"+s,nargs=2,metavar=("W","FILE"))
    opts.add_argument("--emit-compressed",type=int,choices=(4,6,8),metavar="W")
    opts.add_argument("--emit-topologies",action="store_true")
    opts.add_argument("--emit-grids",action="store_true")
    opts.add_argument("--emit-eight",action="store_true")
    opts.add_argument("--emit-grid-lifts",action="store_true")
    opts.add_argument("--emit-small-marks",action="store_true")
    opts.add_argument("--emit-exceptional-example",action="store_true")
    opts.add_argument("--try-requests",metavar="FILE")
    opts.add_argument("--counts",action="store_true")
    args=parser.parse_args(argv)
    if args.try_requests:
        with open(args.try_requests,encoding="utf8") as f:
            for line in f:
                row=json.loads(line,object_pairs_hook=no_duplicate_fields)
                if "arcs" in row:
                    job=(row["w"],tuple(row["arcs"]),tuple(map(tuple,row["pairs"])),
                         tuple(row["shifts"]),tuple(row["eps"]))
                    ans=compact_job(*job,budget=1500)
                    require(ans is not None,"bounded compact search found no witness")
                    flips,cs,_=ans
                    check_cap(job,flips,cs)
                    row.update(flips=list(flips),colours="".join(map(str,cs)))
                else:
                    require(set(row)=={"relations"},"expected a compact or marked-base request")
                    ans=mark_search(tuple(row["relations"]))
                    require(ans is not None,"bounded marking search found no witness")
                    row.update(tours=ans[0],runs=ans[1])
                print(json_line(row),flush=True)
        return
    if args.counts:
        print("13 topologies; 10 certified rectangular grids; %d certified small markings; %d witnessed failures of the marking"%
              (len(SMALL_MARKS),len(SMALL_NEGATIVE)))
        print("orders 13..198: %d sufficient three-run marking requests"%sum(1 for _ in base_keys(13,198)))
        print("width compact exceptional_including_known bounded_direct")
        for w in range(4,27,2):
            print(w,42*(w**3+8)+(12 if w==6 else 0),exceptional_count(w),direct_count(w))
        return
    if args.emit_compressed:
        for job,flips,cs in archived_caps(args.emit_compressed):
            print(json_line(dict(cap_key(job),flips=list(flips),colours="".join(map(str,cs)))))
        return
    if args.emit_eight:
        for key in eight_keys():
            trails,runs=eight_word(key)
            print(json_line(dict(residues=list(key),trails=trails,runs=runs)))
        return
    if args.emit_grid_lifts:
        for key,(flip,residual) in sorted(GRID_LIFTS.items()):
            print(json_line(dict(grid=list(key),flip=flip,residual=residual)))
        return
    if args.emit_grids:
        for key,word in sorted(GRID_WORDS.items()):
            print(json_line(dict(grid=list(key),colours=word)))
        return
    if args.emit_topologies:
        for key in quotient_patterns():
            print(json_line(dict(topo_key(key),tours=direct_witness(*topo_representative(*key),nonzero=True))))
        return
    if args.emit_exceptional_example:
        key,tours=TRANSVERSE
        print(json_line(dict(ex_key(key),tours=tours)))
        return
    if args.emit_small_marks:
        for rel,t,r in SMALL_MARKS:
            print(json_line(dict(mark_as_dict(rel),tours=t,runs=r)))
        return
    choices=(("eight",eight_keys,lambda key:{"residues":list(key)},
              ("trails","runs"),eight_external),
             ("grid_lifts",lambda:iter(sorted(GRID_LIFTS)),lambda key:{"grid":list(key)},
              ("flip","residual"),grid_lift_external),
             ("grids",lambda:iter(sorted(GRID_WORDS)),lambda key:{"grid":list(key)},
              ("colours",),grid_external),
             ("topologies",quotient_patterns,topo_key,("tours",),topo_external),
             ("marked",lambda:base_keys(13,198),mark_as_dict,("tours","runs"),check_mark),
             ("small_marks",lambda:(tuple(q[0]) for q in SMALL_MARKS),
              mark_as_dict,("tours","runs"),check_mark))
    for name,make,ob,fields,check in choices:
        path=getattr(args,"check_"+name)
        if path or getattr(args,"list_"+name):
            run_catalogue(make(),ob,fields,check,path)
            return
    loops=(("compressed",cap_manifest,cap_key,("flips","colours"),caps_external),
           ("exceptional",exceptional_requests,ex_key,("tours",),check_exceptional),
           ("direct",direct_keys,direct_as_dict,("tours",),check_direct))
    for name,gen,ob,fields,check in loops:
        params=getattr(args,"check_"+name)
        w=getattr(args,"list_"+name)
        if w or params:
            if params:w=width_value(params[0])
            run_catalogue(gen(w),ob,fields,check,params[1] if params else None)
            return
    default_checks()

# Explicit small certificates and exhaustive negative marking counts.
TRANSVERSE = [[4, 0, 1, 0, 3, 3], [[0, 3, 2, 13, 8, 9, 14, 10, 26, 21, 25, 41, 46, 47, 43, 40, 39, 23, 27, 22, 18, 30, 31, 19, 20, 16, 17, 1, 34, 45, 29, 24, 28, 12, 15, 44, 33, 32, 35, 36, 37, 42, 38, 5, 6, 11, 7, 4], [0, 1, 2, 35, 46, 34, 39, 43, 42, 41, 37, 32, 44, 47, 14, 15, 3, 4, 8, 11, 10, 6, 22, 38, 33, 45, 12, 13, 29, 17, 21, 20, 24, 40, 36, 7, 23, 18, 19, 16, 28, 31, 27, 26, 30, 25, 9, 5], [0, 12, 11, 27, 28, 17, 22, 26, 31, 47, 42, 46, 13, 1, 5, 21, 16, 32, 36, 20, 25, 24, 23, 19, 35, 39, 6, 2, 18, 29, 30, 14, 3, 7, 8, 41, 45, 40, 44, 43, 38, 34, 33, 37, 4, 9, 10, 15], [0, 16, 31, 15, 11, 40, 41, 36, 39, 38, 37, 21, 22, 23, 20, 4, 5, 10, 43, 27, 24, 8, 12, 1, 6, 7, 2, 14, 13, 9, 42, 26, 25, 29, 28, 44, 45, 46, 30, 19, 3, 32, 47, 35, 34, 18, 17, 33]]]
SMALL_MARKS = [
    [(9, 1, 1, 1, 3, 0), [[0, 1, 2, 3, 6, 7, 4, 5, 8], [0, 8, 7, 6, 5, 2, 1, 4, 3], [0, 1, 7, 8, 2, 3, 4, 5, 6]], [[2, 1, 0, 8], [8, 7, 6, 5], [5, 4, 3, 2]]],
    [(9, 1, 1, 2, 3, 0), [[0, 1, 7, 5, 8, 2, 4, 3, 6], [0, 2, 3, 5, 6, 4, 1, 8, 7], [0, 8, 6, 7, 4, 5, 2, 1, 3]], [[4, 3, 6, 0], [0, 7, 8, 1], [1, 2, 5, 4]]],
    [(9, 1, 1, 4, 3, 0), [[0, 4, 8, 7, 3, 2, 6, 1, 5], [0, 3, 4, 1, 2, 7, 6, 5, 8], [0, 1, 7, 4, 5, 2, 8, 3, 6]], [[1, 6, 2, 3], [3, 0, 8, 5], [5, 4, 7, 1]]],
    [(10, 1, 1, 1, 2, 0), [[0, 9, 1, 3, 5, 7, 8, 6, 4, 2], [0, 1, 2, 3, 4, 5, 6, 7, 9, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]], [[1, 9, 0, 2], [2, 3, 4, 5], [5, 6, 7, 8]]],
    [(10, 1, 1, 1, 3, 0), [[0, 9, 2, 1, 8, 5, 6, 7, 4, 3], [0, 1, 2, 3, 4, 5, 6, 9, 8, 7], [0, 1, 4, 5, 2, 3, 6, 7, 8, 9]], [[5, 6, 7, 4], [4, 3, 2, 1], [1, 0, 9, 8]]],
    [(10, 1, 1, 1, 4, 0), [[0, 1, 5, 4, 3, 2, 6, 7, 8, 9], [0, 4, 3, 2, 1, 7, 8, 9, 5, 6], [0, 1, 2, 8, 4, 5, 6, 7, 3, 9]], [[8, 9, 0, 1], [1, 2, 3, 4], [4, 5, 6, 7]]],
    [(10, 1, 1, 2, 2, 0), [[0, 9, 1, 3, 5, 7, 8, 6, 4, 2], [0, 1, 3, 2, 4, 5, 6, 7, 9, 8], [0, 8, 6, 4, 3, 5, 7, 9, 1, 2]], [[2, 4, 6, 8], [8, 0, 1, 3], [3, 5, 7, 9]]],
    [(10, 1, 1, 2, 4, 0), [[0, 9, 1, 5, 4, 3, 7, 8, 2, 6], [0, 1, 7, 5, 6, 4, 8, 9, 3, 2], [0, 8, 6, 7, 9, 5, 3, 1, 2, 4]], [[4, 5, 1, 9], [9, 3, 2, 0], [0, 8, 6, 7]]],
    [(10, 1, 1, 3, 2, 0), [[0, 3, 4, 1, 9, 6, 7, 8, 5, 2], [0, 9, 2, 1, 8, 6, 3, 5, 4, 7], [0, 1, 3, 2, 4, 6, 5, 7, 9, 8]], [[4, 3, 0, 2], [2, 1, 8, 6], [6, 5, 7, 9]]],
    [(10, 1, 1, 3, 3, 0), [[0, 9, 6, 7, 8, 1, 4, 5, 2, 3], [0, 1, 8, 5, 2, 9, 6, 3, 4, 7], [0, 3, 6, 5, 8, 9, 2, 1, 4, 7]], [[8, 1, 4, 5], [5, 2, 9, 6], [6, 3, 0, 7]]],
    [(10, 1, 1, 3, 4, 0), [[0, 4, 3, 2, 9, 8, 5, 1, 7, 6], [0, 1, 2, 6, 3, 7, 8, 4, 5, 9], [0, 3, 9, 6, 5, 2, 8, 1, 4, 7]], [[9, 8, 5, 1], [1, 2, 6, 3], [3, 0, 7, 4]]],
    [(10, 1, 1, 4, 4, 0), [[0, 4, 8, 7, 1, 5, 9, 3, 2, 6], [0, 1, 2, 8, 9, 5, 4, 3, 7, 6], [0, 9, 3, 7, 1, 5, 6, 2, 8, 4]], [[1, 5, 9, 3], [3, 7, 6, 0], [0, 4, 8, 2]]],
    [(11, 1, 1, 1, 3, 0), [[0, 1, 9, 10, 2, 5, 6, 3, 4, 7, 8], [0, 10, 9, 8, 7, 6, 5, 4, 1, 2, 3], [0, 10, 7, 6, 9, 8, 5, 4, 3, 2, 1]], [[2, 5, 6, 3, 4, 7], [7, 8, 9, 10], [10, 0, 1, 2]]],
    [(11, 1, 1, 2, 3, 0), [[0, 1, 9, 10, 2, 5, 8, 7, 4, 6, 3], [0, 10, 1, 3, 2, 4, 5, 7, 6, 9, 8], [0, 2, 1, 4, 3, 5, 6, 8, 10, 7, 9]], [[9, 1, 0, 3], [3, 2, 4, 5], [5, 6, 8, 10, 7, 9]]],
    [(11, 1, 1, 2, 4, 0), [[0, 2, 1, 3, 4, 6, 5, 7, 8, 9, 10], [0, 1, 10, 8, 4, 5, 3, 7, 6, 2, 9], [0, 4, 2, 3, 10, 6, 8, 1, 5, 9, 7]], [[4, 6, 5, 7, 8, 9], [9, 0, 1, 10], [10, 3, 2, 4]]],
    [(11, 1, 1, 2, 5, 0), [[0, 1, 7, 2, 3, 8, 6, 4, 5, 10, 9], [0, 5, 7, 9, 3, 4, 2, 8, 10, 1, 6], [0, 10, 4, 9, 8, 7, 6, 5, 3, 1, 2]], [[8, 3, 2, 7], [7, 5, 0, 6, 1, 10], [10, 4, 9, 8]]],
    [(11, 1, 1, 3, 4, 0), [[0, 8, 9, 1, 2, 5, 6, 3, 10, 7, 4], [0, 3, 4, 8, 1, 5, 9, 2, 10, 6, 7], [0, 1, 4, 5, 8, 7, 3, 2, 6, 9, 10]], [[3, 10, 7, 4, 0, 8], [8, 1, 5, 9], [9, 6, 2, 3]]],
    [(11, 1, 1, 3, 5, 0), [[0, 3, 6, 9, 8, 5, 2, 1, 4, 7, 10], [0, 6, 5, 10, 2, 3, 4, 9, 1, 7, 8], [0, 1, 6, 7, 2, 8, 3, 9, 10, 4, 5]], [[10, 7, 4, 1, 2, 5], [5, 6, 0, 8], [8, 3, 9, 10]]],
    [(11, 1, 1, 4, 4, 0), [[0, 10, 6, 5, 1, 2, 9, 8, 4, 3, 7], [0, 1, 8, 7, 3, 10, 6, 2, 9, 5, 4], [0, 4, 8, 1, 5, 9, 10, 3, 2, 6, 7]], [[4, 3, 7, 0, 10, 6], [6, 2, 9, 5], [5, 1, 8, 4]]],
    [(11, 1, 1, 4, 5, 0), [[0, 1, 2, 7, 8, 3, 4, 9, 5, 10, 6], [0, 4, 10, 9, 3, 7, 1, 8, 2, 6, 5], [0, 10, 3, 2, 9, 8, 4, 5, 1, 6, 7]], [[3, 4, 9, 5], [5, 6, 2, 8, 1, 7], [7, 0, 10, 3]]],
    [(6, 1, 2, 1, 2, 0), [[0, 6, 7, 8, 4, 3, 2, 1, 11, 5, 9, 10], [0, 5, 4, 3, 7, 6, 11, 10, 9, 8, 2, 1], [0, 1, 7, 8, 9, 3, 2, 6, 11, 10, 4, 5]], [[2, 3, 4, 8], [8, 9, 10, 11, 6, 7], [7, 1, 0, 5]]],
    [(6, 1, 2, 1, 3, 0), [[0, 5, 11, 2, 8, 9, 3, 4, 10, 1, 7, 6], [0, 5, 4, 7, 8, 9, 10, 11, 6, 3, 2, 1], [0, 1, 2, 3, 4, 5, 8, 7, 6, 11, 10, 9]], [[3, 9, 8, 2], [2, 1, 0, 5, 4, 7], [7, 6, 11, 10]]],
    [(6, 2, 1, 2, 1, 0), [[0, 5, 4, 3, 2, 1, 11, 10, 9, 8, 7, 6], [0, 1, 7, 3, 9, 8, 2, 6, 11, 5, 4, 10], [0, 1, 2, 3, 4, 8, 7, 6, 11, 10, 9, 5]], [[9, 8, 7, 6], [6, 11, 5, 4, 10, 0], [0, 1, 2, 3]]],
    [(6, 2, 1, 2, 2, 0), [[0, 6, 11, 5, 1, 7, 9, 3, 2, 8, 10, 4], [0, 1, 11, 7, 8, 9, 10, 6, 2, 4, 3, 5], [0, 10, 11, 9, 5, 4, 8, 6, 7, 3, 1, 2]], [[5, 11, 6, 0, 4, 10], [10, 9, 8, 7], [7, 3, 1, 2]]],
    [(6, 2, 1, 2, 0, 1), [[0, 10, 4, 8, 7, 3, 9, 5, 11, 1, 2, 6], [0, 1, 7, 6, 11, 10, 4, 3, 2, 8, 9, 5], [0, 6, 2, 8, 4, 5, 11, 1, 7, 3, 9, 10]], [[6, 0, 10, 4], [4, 3, 2, 8, 9, 5], [5, 11, 1, 7]]],
    [(6, 2, 1, 2, 1, 1), [[0, 5, 4, 3, 9, 10, 1, 11, 6, 2, 8, 7], [0, 10, 11, 4, 7, 6, 3, 2, 1, 8, 5, 9], [0, 1, 7, 3, 10, 4, 8, 9, 2, 11, 5, 6]], [[11, 6, 2, 8], [8, 5, 9, 0], [0, 1, 7, 3, 10, 4]]],
    [(6, 2, 1, 3, 2, 0), [[0, 9, 10, 1, 5, 11, 6, 7, 8, 2, 3, 4], [0, 1, 2, 11, 7, 9, 3, 6, 8, 10, 4, 5], [0, 6, 10, 11, 9, 8, 5, 3, 1, 7, 4, 2]], [[11, 5, 1, 10], [10, 8, 6, 3, 9, 7], [7, 4, 2, 0]]],
    [(12, 1, 1, 1, 2, 0), [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11], [0, 2, 4, 6, 8, 7, 5, 3, 1, 11, 9, 10]], [[8, 7, 6, 5], [5, 4, 3, 2], [2, 0, 10, 9, 11, 1]]],
    [(12, 1, 1, 1, 3, 0), [[0, 1, 2, 3, 6, 9, 10, 7, 4, 5, 8, 11], [0, 1, 10, 11, 2, 3, 4, 5, 6, 7, 8, 9], [0, 11, 10, 9, 8, 7, 6, 5, 2, 1, 4, 3]], [[0, 1, 2, 3], [3, 4, 5, 6], [6, 7, 8, 9, 10, 11]]],
    [(12, 1, 1, 1, 4, 0), [[0, 4, 5, 6, 7, 3, 11, 10, 2, 1, 9, 8], [0, 1, 5, 4, 3, 2, 6, 10, 9, 8, 7, 11], [0, 1, 2, 3, 4, 8, 7, 6, 5, 9, 10, 11]], [[4, 5, 6, 7], [7, 8, 9, 10], [10, 11, 0, 1, 2, 3]]],
    [(12, 1, 1, 1, 5, 0), [[0, 5, 4, 3, 2, 9, 10, 11, 6, 1, 8, 7], [0, 1, 2, 7, 6, 5, 10, 3, 8, 9, 4, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]], [[5, 4, 3, 2], [2, 1, 0, 11], [11, 10, 9, 8, 7, 6]]],
    [(12, 1, 1, 2, 2, 0), [[0, 2, 4, 5, 3, 1, 11, 9, 7, 6, 8, 10], [0, 1, 3, 2, 4, 6, 5, 7, 8, 9, 10, 11], [0, 2, 1, 11, 9, 7, 5, 3, 4, 6, 8, 10]], [[0, 10, 8, 6], [6, 4, 2, 3], [3, 5, 7, 9, 11, 1]]],
    [(12, 1, 1, 2, 3, 0), [[0, 1, 4, 2, 5, 7, 10, 11, 8, 9, 6, 3], [0, 2, 11, 9, 7, 8, 5, 6, 4, 3, 1, 10], [0, 11, 1, 2, 3, 5, 4, 7, 6, 8, 10, 9]], [[6, 9, 8, 11], [11, 2, 0, 10, 1, 3], [3, 5, 4, 7]]],
    [(12, 1, 1, 2, 4, 0), [[0, 1, 2, 6, 10, 11, 3, 7, 9, 5, 4, 8], [0, 2, 4, 6, 8, 7, 5, 3, 1, 11, 9, 10], [0, 11, 7, 6, 5, 1, 9, 8, 10, 2, 3, 4]], [[7, 3, 11, 10], [10, 0, 2, 4, 6, 8], [8, 9, 1, 5]]],
    [(12, 1, 1, 3, 3, 0), [[0, 3, 6, 5, 8, 11, 2, 1, 4, 7, 10, 9], [0, 9, 6, 7, 8, 11, 10, 1, 4, 5, 2, 3], [0, 1, 10, 7, 4, 3, 6, 9, 8, 5, 2, 11]], [[1, 2, 11, 8, 5, 6], [6, 9, 0, 3], [3, 4, 7, 10]]],
    [(12, 1, 1, 3, 4, 0), [[0, 9, 1, 5, 8, 11, 7, 10, 2, 6, 3, 4], [0, 1, 4, 8, 7, 6, 10, 9, 5, 2, 11, 3], [0, 11, 10, 1, 2, 3, 7, 4, 5, 6, 9, 8]], [[2, 10, 7, 11], [11, 3, 0, 1, 4, 8], [8, 9, 6, 5]]],
    [(12, 1, 1, 5, 2, 0), [[0, 11, 10, 8, 9, 2, 1, 3, 4, 6, 5, 7], [0, 2, 7, 6, 1, 8, 3, 5, 4, 11, 9, 10], [0, 1, 11, 6, 8, 7, 9, 4, 2, 3, 10, 5]], [[10, 11, 0, 7, 5, 6], [6, 1, 8, 3], [3, 2, 4, 9]]],
    [(12, 1, 1, 5, 4, 0), [[0, 11, 6, 10, 5, 1, 9, 2, 7, 3, 8, 4], [0, 1, 2, 6, 5, 4, 11, 3, 10, 9, 8, 7], [0, 5, 9, 4, 3, 2, 10, 11, 7, 6, 1, 8]], [[1, 5, 10, 6, 11, 0], [0, 7, 8, 9], [9, 4, 3, 2]]],
    [(12, 1, 1, 5, 5, 0), [[0, 5, 4, 3, 2, 9, 10, 11, 6, 1, 8, 7], [0, 1, 2, 7, 6, 5, 10, 3, 8, 9, 4, 11], [0, 5, 10, 3, 8, 1, 6, 11, 4, 9, 2, 7]], [[11, 6, 1, 8], [8, 3, 10, 5], [5, 0, 7, 2, 9, 4]]],
]
SMALL_NEGATIVE = [
    [(3, 1, 3, 1, 0, 0), 48, 2],
    [(3, 3, 1, 0, 1, 0), 48, 2],
    [(3, 3, 1, 0, 0, 1), 48, 2],
    [(3, 3, 1, 0, 1, 1), 1584, 8448],
    [(3, 3, 1, 0, 2, 1), 1584, 8448],
    [(9, 1, 1, 1, 2, 0), 41, 10],
    [(9, 1, 1, 1, 4, 0), 41, 29],
    [(9, 1, 1, 2, 2, 0), 41, 29],
    [(9, 1, 1, 2, 4, 0), 1584, 8448],
    [(9, 1, 1, 3, 3, 0), 55, 3],
    [(9, 1, 1, 4, 4, 0), 41, 10],
    [(11, 1, 1, 1, 2, 0), 79, 12],
    [(11, 1, 1, 1, 4, 0), 145, 177],
    [(11, 1, 1, 1, 5, 0), 79, 45],
    [(11, 1, 1, 2, 2, 0), 79, 45],
    [(11, 1, 1, 3, 3, 0), 145, 177],
    [(11, 1, 1, 5, 5, 0), 79, 12],
    [(4, 3, 1, 0, 0, 1), 126, 6],
    [(12, 1, 1, 4, 4, 0), 130, 5],
    [(12, 1, 1, 5, 3, 0), 43200, 0],
]

# Degree-constrained edge colourings, in cap_manifest order.
CAP_DATA = {
    4: (
        b'c-nP&d0dTa)OOEvUu*B(ZZ}AiB&j5oRFWhKNs^ExNfMGdoscBS6q3xLlOze9ge1cu9g@&V#}JYvolKdM5a+$g`~80JAKxE)S'
        b'!q4@v+gxs*N%k=liB;pmMpBJ2g^2*vz(KknA#sAYaG{ug*_@~C;l>JMT_-WSYQ{Hec6OL7b=*=*^#X2LLoD6F=rXg9pU<6y1'
        b'*{1@MO6!%~|%Ok!<Hl6;^Y69INSj76vzl3Gf&;M_?&Oy0i4D&MYHuDy!XL$}TTiz|LNAXW_>s2($cKVAWe~Sz!Hg+}2(uV2B'
        b'L~EOe?SYg8S;ie^}|7jJI<^e`xFH)}4L!p^(sv1}Jtme^Cl0wkT8LGKal?EKL`J@xJ}4SrF*MK)&PX4bePfKBh9i|n(z1ZI6'
        b'Oi+#T)V=;q$m`0`<%c&Ju_Oce19LQMdjgBn0O^dyKUcllyOPJ{k6;@Sk&WbklXI@I@S%R4zEA`4|R$84{+zd~qnCHmi9xP;y'
        b'z5;W6-ih7lq{70=G?<&8Dyz!WW=etyJO9OoZT&BgxmlXC<SPnxJ3$53kGqI0>Fz={|IbXey*qw>3dT2M=kz3zZGWcBn&*hju'
        b'q#+?Q8%$IfW2aBEYGtGdl8bx!gl4dbWzFzUJYi=S^+;2g|OFQB9g|bGgfit01HbS^D|X#_cYla?LJHq(v>C8v1dUu3s~CjF|'
        b'4ZBNp>RNfxXQc_489=lgLW)-?Q-bomi1z0>>GL!Oj;avW!c^*x7r=OmpQ%<~Q4tHLF>$sOX8T<x(c|nxey^Y^~V#8_{g_hCk'
        b'Wr83W<b%Su4eqEZ3bi|z?%OnJ!gJvc*-1PxUnyY2x)#^PNv7A@_J#*>b}%))YC2=K0z2}miKD6siEE+C<=s(@DyKWVb>pLep'
        b'V*U>C2!UU~ez6|vj7waJ=)_@;B*h)m+!gMKno3{-?wa;{z^<I5u^tB1oI}Q<9{+A}$WEqHXJG}+Sqdvp}T@#TY=|f1Fr^1+='
        b'X2YfbdWOQ|UsO@Fb(z4ToxUJ!A6K#^6A<b$NI>|VH2$hNNg^U&PhxOYapR>qq(4}g@o8jNZxG>nx>AJWt>+pnEc`ec4Q2_Lz'
        b'C>Nd9=KSt<j{DSdcIJ=Zgi5I-OVpy8gJgArYu<o*K)ZOZbRNN)OLR^LHhd+U;!(>A&>RruSxC8pkdpczu)AD!15EX!|CyLz-'
        b'UgCh#;qtQW!2eE@9b~Z(!sv0vV_73oI`tl{tl_u&~F~O!PX8#&9PfHPV%fnn)R(T*H;o^yeC7wss=my6KKGYU<1c*!<R+a6W'
        b'aS0M{=H87#Kml416DO#yFDc9!D(n7taf@Gu;BaLAUS(R8#3oh+#Y^QCD((Wc%!v720g#?r$wcx0&wY-gS$vNicnKXW}>(i!P'
        b'VuMOI*!b-++Z?4wr!n^u{jJeE=7iVu|W^dlHSE47o!2iw9ehs%Dp;`Q&LO^<5lE7RhOkl6}Hy~RwPs*AXJirAW7zX2VW@aKl'
        b'$+<UvC~S3(6)WOTm+h<KDN5=qLHJ*;0&YkS3D8KM%HO-CM9$LB|IP9)-a+HC(E>8^zDW^x&j`#ZkMS<@=J)8v-{|hs4A-Upo'
        b'spfuPsq0IA+ogw2l2ME1i1ZVq6qu3Is)p$l?bg1;~7eIW;3RCS_9TA-wLc@_+Kzo3ly1gv;&gM^F*f6tsM2APV~d8e+G)Ea)'
        b'=kOdZ?BFqsE{PNL+8m*!e$-SV*TQ%zx4t_`N;AUD&vUwS{~_hUGiSPZLC+eAO98-Y;UvUK*&3>`z4^bFG<yogu{Mr|S;hKW)'
        b'MMbaOQU2{DTW)|lKE<|f<uWaz<rErEFE!qnQh=+Z?QrW)EJ?BYB{)EW=z3XNtRfo*4LOik?_WcSJil<H=1w-Ae{1~n1Mff)='
        b'+2_r<NW8a0<Nr$mA_0`NnKLoQIdJFIjR}nF{?Y+S4=WT@N_3p~dxw(-gzw3^WNh<}sSaF^^n=}~igM;|dpZROsUU&+~oFx^Q'
        b'Xl4aP6@STtkZA%=#GRF~&<=~3-kW|bZCPh#;kbrvm$cx)GE*Mg-KSW=V>v7J-Na<qBiMAkBsRV8U_@FQ2rM!z9_H!|3~9xAy'
        b'lJ-;u=WfaCaCZ+W41!pp5pAsyX27Q)X0#wD~Crj{Sf<^W4LKeVKDm<iNLtexbQ>KiQT|vcl(5zdl54BJ}8)_J~3fp{A6aj<v'
        b'ntL#KX_O43`ymq-^!rOU(cGRcQW^UN<+M-aN-N#>%d1;d{Uo8LRCbf{3s&ycmC^Df{3bU_SpofU(+h0lvol1nfLt)(76#Dka'
        b'EPzRK6tAth^68XxL|t$!|6AWW~XF2dII=!JsA-z111oIMkbYkwzX2iNLA?Og9D<md6eN&9Nu5B~p&B5d|HDiD0;9KZJN!zzd'
        b'!uvvg<-#3Kq`KM*9^`9;*o)6BZ(iX<7$L@f}!tK_G%r#=Le)&f)I3>8q;2k?hh4qZrLrO|FU4+N-e9AAFNm2cIZU;ETA0QMB'
        b'?y7^P!R`#jZddj}X+?-3oHuA&pz*KOGGzZ2AmaPkOGi=EdWu(Rug?R~IO{JNlrAsgVmps~%AG!L$iB2i14aHm8gSXSlKVS@Y'
        b'he$c%itq!G{O7Vdw3Tf*iM)`dXgHNqqO*xx#5cBZ{{MaDIW`$qMHgB=<l~dg|3MTDwbT-!iJPPrceY8Vrc07TFQ)q2cT4G;&'
        b'|kLS*?KA@SZBD=@!Fq;r^p82%7Vo5yG09)L@u6OCNRpr&Xb9(nT#M$<M{B)3H5acsZk|=y(EYPrvi%_B_q&>Gc@{#ANN)KuQ'
        b'MpZ0)&qVQ78G5Bn0bM*^SxXA10j8ykp%V-uw)P;b$|>}6y0Azvrz<HD{MhU!Ib3}d?dCPhW|b>3WEQtjarYoLMbo?P?OJ1Rv'
        b'{`l#dZ`TUL$<|wyE*p*wMi1_lKGkkW=;{{$`sX%tzsXp!5FTWKbLF&tWa`?~cCqdHJO&Ul#@|br+-<2vTShSGPX3)yPg4{$z'
        b'^YlbH8qJS)MQqzYBKG9Ot0KsxMTJh-XB!J}*q&5|S6xr_K+9iq)ZnGEcm}-J$LhD2z-_*I_(shjIGpOH2_@r`a(GSbsfwNV{'
        b'!@YL(-kV18=&Qeu)U7GFl)_MIqEhJ(LkMB(k+CI-#ZCm|Gw6NtEHb6!rt8F_xdYE7mdT;_QKBHdxyd4-B6Ajy3f->(}T$-C^'
        b'|h$0kKEPb!eFM?SjPb`v_yQd3%*;U+x0AY`zgTZ0)CkkU3X6A}?pY4vb$6BgFllLU^mtlOlE8Y!!GW{iTl$7u2*7o4ZDX`FF'
        b'aDBYQ^ZV*ZbV?ML<$G32J8hrq0V84`|Omf}R>h0Z8d@7ao3FI#!KFFR_$j#V1N?tJWU4iXC0(O7d<2HDk+fpEPPr-oVcw#(Y'
        b'>wz`bcMA2;j?g;zrqsikOXaa?5u`M#ZdyK>lHKPc)EBgqT>rungSm`(b)mnjSa5;TNfMR)pGR}4z(E&<>Hpy_~!$(J$ogXm|'
        b'c`bRKaOwDn7ftcTg@~=`qYfLVnS?Y0*LtAeE)8huO(7Vktx<+YoW6*=f4U1u(~Gde*0?GKOgE;PBdtYHWo_%%p)ya`0VUtcz'
        b')J50B1dnA0nEpC=#03ox4Ob~z)@n}%i5UtgE}a!Zc&BCvlEus=@q7q8w)1tLc^8&X7uCKAsdwRP%<rr*xJ*knBJme#)394M$'
        b'tXhUc80tLNQA_v=gj5D|dtSovFN%@4P8TnDnnci0HFl_+|HWo;@1Z?U{*)e`W}5h~6l;e$UoN#->Ywm_1?DVU#P&hQT0jO(0'
        b'gEKGy|G6Z@MW@Sm|NkT)(HgAMU6<|rvV(Ft02Lx7sW-&F8@-`e4ry_N52n<*o$aW^HAa3aQhA#A)CjE7BOrXkFa-ms;V`5q1'
        b'ev^;qQ6#mG2n)_N4DEX{cN2OnIIx;47tfH`Qb`qYbwi&}vbXALsT|GBpP9Lw02+Qobi5iSf+!NvadjBYdbyZzOjS88TKtBCS'
        b'ECp!J-DN@sva3vhL8~+#YY$HK!Ssi-B#^5|@yrI!(I)4N%|Q%#4SS9uqP~k1F-vDnhJWKaWlHxgu@+$0{1+%JGiD~=vC;24!'
        b'+PyHU&xdH8^|(ij=|-9k_l<J_t*t;I^#K&L&hJcdv|<iiH5}50dVfQX)Cbzz5<nZReGVQ>rmctZ@OJa*yLBmC|di+6mre+;L'
        b'n9^`(p|kXLP-VqKL%%KMg5N*D_UTH+LP=<vQ+uGUO@jDE>nZw?g;~suD-dqwNU;Is%K$M%o}`$L<JnjU36rRrbo|hp{ztb{C'
        b'wmt_g>8mz{w5l?emM+27(ak4ApkD0*<=!`}j88V3DI#a2xr0?BRr|HCsjt$!%lXvoY(6r54$<K(@=gQ)I?Vw*^JJ0B4R=>P5'
        b'EPcimGv_+Cl^bQuu=KN}oSPQ-y&&2FPCpqN@CA{V!H~j>^wd0Eeh%i23OnD7McM4=(Cr=ca`K^zTbh<eR8RLUxFxz0qH&)+G'
        b'hVa(a%|&Zx?(0usprp7C^Zx_~81y(Ohr!7z6)1h57fr2|F1`X4g>>yMQc=Zo1Chd(+wi^K82D^2igJ!FqM`}rPQuSBp|I&(r'
        b'J_m|8-a4#DhCS`_V|b1m`L+Qvfnpjuz;lMF9o>V<HJhISQfWggvHs{8RYb7$-e^RGh=$g-7!gu@crA5P*tN=X92l-1*Vj-dF'
        b'3!U!~q)dlr%Kp4?@X+MS7S!rMe%yO<zmUP@S%U6N_s5!_b1ys)FRLMJVXsI0?yLdQBjgs~#NyjrkihplA2D0x_NRQYdWNznn'
        b'}qz06g>{C0{mawU1{$Qw38WcJRsZ2P_?EUZ8i=BYh7M>M(l^OG9C85J^h2|J%-2CF;8>M$SeV8BvGErit^#@URXp$LP&Pj_H'
        b'<m+fFpBl<$oF-}0FuZqA7bB8jINY|gA$S^e|jg8dA5j75+QUjaeP-e*~pUy2VJdy$9;Wwl#NZ*j%wfxNHOSR!Yr=Q5al>dv0'
        b'Keh<Cd%2eLhQ1F3mNR$&-pl$ZBf#~f2#0_LlAjujS$Unw=7!?M%?Sc5cAxA3n_FKbtWoh6$(~a+VAwMX%x{Ga3MUVh!fKJ31'
        b'SLJDDdUF0FwQlfTohSe(9xd?>Xa`iv+@~RA)Zi(Y_8k|&4C^=1kXPwM|cNYU1SAJ=Q}DrMFrl)wNmEYwGXUgFY&EWH(O*mo9'
        b'3|j%XhF!)eG!I@pR^<zmRQ+J%y|=-WpNP9GeF3y~aD^T$u#Ze@m9Iot58EJN^Y&`uKS$%Dk<N<SmhU@K~bHiAZTT0m(NHc3^'
        b'%RFEHQXyYRMvJ1yRME5cY+Rb(D&Usy6fAbWXtz$5QAUm;QH5~NrY=Z*v3$dI>!17@Ss9I2-tE8yP!9RdFuB_7dds|8lJ<u8~'
        b'8t>KqhrD_U|7Dq69hoOiX#946k`K#EI>>y<^i`=00WeyPkDvF1r_BSj(|A}{Ukg6#YZ%>7mIj3P-u4?$1<-%$`&M#|UGj^o!'
        b'F~}Bv=j`hVpP?3Wj>xcm&u0!#58q{02gk7Z566Bw;1T~4Os(@*WNpm@D`BZ93Um}v`sZr}yD(@!Y$Bd&FeUZw(0F)HfLHVi0'
        b'j=4A5>&t4tK2Shx-|)?5t>w?bI@00MTQ*_@#iFwg+*(zvoHJNZB9S1;P^AF+;<Htm~6)Cmpo%`iFZ+{Y0{BtE!@qj4!uLcSp'
        b'NFDTOC=0fr90wda|-hzN~CTH<b3CtPJnM5e%*Bd_rYLBoT8w><aI5dNMrFZDgz^#{_w=jX58C^MJ7&gAX__Q{_XeStJ-8;}f'
        b'&+A)kHzUUdTUH|cQ_QuTycr#PXoZ>|7w-2#TVerZg+;D^cxLk4%1yI`71W(ZTR)<AvNlLF#Wo#ad}ClrcRGYA{@4C9&Ta149'
        b'upp4pYJp~-OXUj+5<6AIw<v;mn*zwt3I$H~h(?>Po7WElODd5PedK6Ec%NrY!1zf6vzNW4Mg|GC9Deg6*NW$@d!muM?@}qvN'
        b'<c=;(UBZBz<U+8-9BbBg>MKiZn#$a^m7#nhr=bD+SBW(*So)x4%;MY-+|69fBcPR{&Zb)%vWj`utU}cU8YIY2HJ&en+cvvIW'
        b';$#)9=tUdQ2QI_b#o1uBH@%hka@X8gzK=jF7QrK2*`4s0L1m+1Ut2oL0tTuF~|M7Ff_gl<PJL^{h8Xx+BXPq8YQyQRdKL6Q^'
        b')XrKqnx1#X1q@12=JTd?II^yRCnTwA;hYpf<U`z+#<xqcxnfTcZ&<$}s9w1NKT^feqh(kmjE1B7A;N=G)e88d%m51FTkO9$0'
        b';-)dZfRuPRFX2Wg}H*j<95%H72%Pv{GjhjU_$KAUygMbfZkvUbtr7cGZ=jG+Y#pWoL+_TGg?sCgeHh5nQEoScqb*cI6oi#p('
        b'YRa8fKj$NeNu7w^`(naRNQ8QV{#`E0lct7SIHwg&~PRn38>A)Z~H^mCDn)zZMUX5-wLRser1L3`yH;6|U4trgjM#zvb(nc9A'
        b'{=-z!=$itBJQ!3Dzd!lZ+WP*16nTxaO|ju!i5@ODUsGW%2`11{`ey;6miVh<i0*lNw77Hs<!yPLFl6WnO%xj1aqQKiZv}Y|o'
        b'4Jr!F;4YO21%h4bXNk&wjdRx+Fy{vdEjRm^a`z2Si$IjF*nLUWF-ypaL{%^yYOk5XN)va(HV=A14c22K9jL}uMNYi$05CO_r'
        b'7%~-d1(!iPiB#WUT4lLgYrgVyx-nQ<$#{mEi8g9Re;iUK|F|#KQ*0Z9A0VR`^vw)4VqVlsXp>Vk^5wz~G>@2u=U2KB&-&>4^'
        b'Nn{ya-v%{$}9Q0}DBWuvZeX<E)9SdXV1*6*AUiuk}`49NkPdcptR#}#ltrKbwLc$JQ@u=qm<H4k;1v9pG6(6t_Y+);7ep22X'
        b'iu>p4eK3t9yy0_F2f5%)M1^-4}M%>h8rf4nAlR-1Lhlt9VHo6eI_Y&bZE!zvSbeVR0{u@kMtk5txTLlgti&SxB+zJ`yhJUqy'
        b'qTgPk=&KI<1s3D%0^gasdTi&|rO=6j4s!~e1f>uM10;>ST7|VrtENHc;RRiojlE<Gt^1?;p*+aU3>qhkMJRnZr4J3`bk4~?y'
        b'NkHJSE`JhjQ(m+GUBwZszRkR(u<$Vu_xwtH8k$pFXDYSzUI#=PhN<(BZduV7ZHnP0s^~?>V%*&RT0%`w*>@k(-RS%V4#e}h6'
        b'ki@eq67PnCLbYQY;yo&c|epE{8JecdU^8W{EQ7Uk*wz|FMAx!*_E`P!;p{5%^y2q)cfYF7pj_+bBSe^znr{XgGR6K=4gvhJv'
        b'HR`@wL+3pIRi)sw(s?Is}qNU(w>HJreM4<Dx?YjCkPTnz;~$cA0(fQGomDloR2J^~8oC<cR3tK`s|>E0P-*R5^Q79GdhO+q^'
        b'Jg;bT_fs^XxJ4EExkL!Rhl2{Q9ONI()U`zPu2nh^D@?J|h=kZ4boPAzdjl0sdmT)**rjEN~CRsvhJ-=nftLlz8d;X~|Tq<Vi'
        b'pz7lX5oKQ<EAZ;s5(Oe}zUYM2&D&-(9rqJxc|B2J304;nF(zNY?9x~(X!JO*gR+(DozS?b+75RuwsFS3)m8%EH;V)~1*vUjN'
        b')6{x+tz6~Tx^$iV+Ah$h#R8b2RrFAq51t=Tj(v^Aj0O@FbNc47o>;^<C8Bct{J%Seg;F#^p656jCzJ*{=_f=d4>z5Fv{aK>F'
        b'TbcjHC)@Kh)4D0XH@Vj6-l?KwlVaXz2h=#b6ag_Imda#sRwpD(rhWU0@df{t5p(%MD;Rem9}mueX%k2L`9{bg_MXFn!}PN2m'
        b'=uWrwrB$t_W*)@vXfRUW0_?3^cRu=w<i5FUKgj&sF+GVGi-4XEmP{RT>3Td3ky{ntHko;@J}>5r`TpsFdAPyM7I2?{nw=%c}'
        b'*QUe~3i~At^K_WxeYmy`C&5NEmd!@k?);=j6vAt`7h!ib1dzei;DB?2JXaQ6B-i{cu*$Tl08+0+>@Vqj-yynYc6J57~C5~PM'
        b'>#cnTBDUCtLppgy1xuSz1<$x*DK6~erR@^5jaX*xOzf$7DzJtFYnYnleS{}%*#N(8;|1uw+Nc3Xy*NJYiyzt}uFt&ANUA(N3'
        b'!#0#Z-M`daCMaKSt-I%_~eAes=FB$AKt|1Y!|Dmyr5Ele~Rt%zpB7hcUJ_y{PSi$T29>JWFdGPp>5QE#0;gnd}__|gq!$Yf&'
        b'763lu@etoum3MZK_Cn#BGBTmoP+@`fET>={&)!>>l9!K1YJURh%3<TO0L(*|)@w`2KI4KGs@#iS5F`Z#*ymKXsI0P{!e<OmD'
        b'yv)D|b*N9~h@xp4n+x2hR#%9wviPr)h&j7446SP^MDgL<`l*Vtvv0>nPDRYtnYk5$$4FCa_H)(ne(+vkh5BP}%%_HM5TPg!q'
        b'O#O<x>Md|;oQ59Ixj%2hxKd*t+c@G%wPN-!FU76Ga1#b6;Aaq&zIQSXG2uSGLIvy#S)>>%z_KELf`&v-!!cF}-_B#-&kEF(X'
        b'ePCKPp5em8?aDBGHdr4QPM^?2n%m2MIFWE`2ohenbcB8OHhpXtFNtt#^0P$rkt3>jzfrFeZpIfn<9oqz7kKm=U5z8BocMsbK'
        b'1RUW^~)yX@-~G6<()4w7_A=2aOCi53us!8>I1+1n>!+K%M4}sP_h+V#1L(GZ{ziobZuTV3mg3rVfiT%_;nqx4<(&*62!eZEA'
        b'Y0i=m3uwqJ-tWT?db-$qEcItLlgJ;6M&iciZV8WY;c2(|fmF@EAP8p3a6&8_N6bZR;hGg6Hj&^E|3_6CrNAa|BI$^KVh`AI~'
        b'jB=(Q~x#<#DzFX|SUSy3UjI0`6#?&Xif|9GXvIbD)dVzP;pm#Jxs5#+I_G+;0ztUsJKD0ag%#eD?n>vZBE@r%Vrff8LU90at'
        b'v4K_t(oGa(*117487_xtsfUTH%|EEUgPX}6x^y1oZHIX!ut`6d$e_DwY+duqf0UKF2m3I4|qB+G=9ljxhx}(|qpcFN_Ihts='
        b'QYV4Ywl#fldBRJAU0s?drmya<3i}<MCQ(#GSU<wscX_u^u4jLwU0AP5w1Cn2!(CCi#W5Y_x8|v$;9>_4l-CuE!-k>vQlOXer'
        b'*gYiWzsegH=g!oXz?AWMcHHZB?9M%^?i~2ZtNy(c+g`4&TbAiXxAJR4IeSvvuXhyi7y!>ki)%eQW4gHPgL+C<GT)uJ>0wFLh'
        b'CF8=ouAzqEv`>CdrEoFAlWdpYVjD(^f5%-WZ+(qs?b^;k{{NIUM~t!e}(LEri8W+c3DFoTChnF=dnKL~G1Q;;?9vCiKhey-3'
        b'WC;w=^{k5z|rH`P_`mX47NhEjIl>J=hcZU3SqQqjZ`Yk{;JrbLT~&-7A7ZI5&*d=LFT14`<jrnDCaRS#T#n8SU8k!uitHbC='
        b'Nb>yy$>xhhzGlOaR*n6o0vU^k*AiAw+-OuVEA9;7q2c72E8=?5&;<1p|mky@PN&6oQTz<%5FrAb-6alLp`jghj^)9@MmuiiM'
        b'-eA3P$WALSCz+$t6~bbdZ`u^s!!tvmsE0Gc1X`W*#fQP$x3)L*yiEK^PjUS@r=8=T=|Gk|QW?cP*J>i}(Lqi{j@~kZ-Q;e2Y'
        b'3K8;oT+}F|B8dS8Bf&6)oA)Bz*_zFK4gU#>LWzUOdooQBdcIHcdQOtt`3NX(%t%VFkUk{8xHjcRwL!VeX6j@8X_Z6T<y<DK4'
        b'$e~f%HdL_;M0?Q`U(x+%>BO6l<#vM&o$SQ_m`LR-j-ozQNqZTuK!QT{yw2T5G}Q*~d}#Fj`k3P{9|Sc_P9rHtolYDX+Fd)2L'
        b'E`+CKlBM1E|iQPA?KkdmA0Y;OT|*3T6zdH+@vK7Oc4rRzp<&f$C9ay;_p6w49dTp~f!Fk6AlmZ<dL)Jt)C0$K<4wMU5BI(_&'
        b'Kj8R6$q)9fcX7XEvRLwk!hD?@*$~q^;ioPE}<AN+_DxER^yFl5grhdF1%cDm@BlkloT|PDZ9G{8aks6fLx9c$hV+Ie?#|y1~'
        b'gP^(Ro;o?&GmhqR{@!j1E031Nm_EwdlB{nVeGn+L_!u7-^-c{XFuHwHhg>gBThH6*>D+1LvcZ)zSFca;5>#HX9fQcLwy%)kV'
        b'by^23my8g0Gnt^znywsB(uG<-9@S>e>YHyOrL8*5NQ`PmEQWaePAfuG-o)RZ+UcMb=%+LLHdJJFw$SR0O1}ren0In|8s~5ow'
        b'pTu0OuxpFNR0c!#yZ1mKq{in^R1uHLoC+P96ezsQOsM*7gx7CAhCW2WP3TEfIV3>sa!LQ^{qdbz#Y84rqF$yujT@8Ab^Ct>+'
        b'lHU7g&M9DRpMI3(yh(w4S<Q;iczj9<&6*j^n!C5lrf$`R3N*bEZ8sq`Q?W(G7PC45#tgcpzW$M@`N2CF|NIa6K5okXB{rE)p'
        b'7*cM)ppfI%3hl0+%^5$Fai=PkG@9QaYlCEvUS#U_2DFv>0x>>~CZcEld=l=KE^yRoTh|k)0vg33%pj!a1gQyRFXj*Zu2g-Ja'
        b'`BIS5@4W;HO6n0PQt~&)6MW44w<#1E`EG;3c^_kAyzAM9ClR>4`|}ap?jP-o^WiTnAV2HHOMPU3Ek}0M+Ov_Ru|!VZIT6P>`'
        b'y2mIA4SPM=b>=Wt({cZeFF!b(aZY$jaMln7;T+-aiu_8M_>I<B<q(~_<$<6+@c0o)%$bcGw{rOB%auBKs9qolOs~gVS`b=aG'
        b'Dx<T)D$*F3J4SaLU*_|A0W={bL<CR7zUF+j~*#Go)JfN`s@*Fh97RSZs&J8EaM1^4Kg9-ed2i!EJ0_SL80ZlSVgAuI3B9Nv~'
        b'@H60bbigRI~2<J+4>Y81CElFuQ-sY)DOD_-A{lK;W#$2_)e-z_NH$k<Xuw#~I+2%qS`8OGz!45hb6^9%)e=SQqV(w>0LNKb<'
        b'T@yD-Sf{n|*XyhbLK19_jkrR0Qw@B5I8f~nJV1ul1e4jNyo%7?{dWf2TQ<V}2_#EI<Xuvrg)E9dVfZE6pHgr2Gd8hExl6)Qo'
        b'lnRIn%?P6K6&hM1>dp)i>C0es7a6o(atKrPCWgr9PZ?jGYc;C3!tusc9<eH)H3A$1N=GC7^_R^^owK+Xs&;wnkVpE+I7a8qu'
        b'jmOlZ+y-Tj>{?-wLDs4%V_6;W@TmCd6Dbzw0M7yTDpub1TvyIXUXV%t`CwAEzm_v7q{7nI`>wYyx-`oWTclKXTldtq{<xVo7'
        b'Z~$)M(7kJSPE(ij=iTvRPwKH67ge+LwRpkb<}ax2GaE#=so4xBkgO{qJ|}C}f29Dqbg@^P>>GSM~}<177UI&goNCDK7j!&Zz'
        b'Z9^f$(ycifLXTe%-|uQdIK($-hwP~qR$6HQ|MBABm^-;2N#&iT-^zp$4y22D-jM6u)2u^3Xkf-|~XPxVQr7a(#FI(+>hG!!p'
        b'>2iLv&Daf2mQZkUMRY=jC`@sm`odr|4+>D)q@{EDnC|67|fd7Y_-l!{4@x}Z8hZ^BI*meZmb5nbAa$huo+A?-<_)-3d$Es%T'
        b'1Z~V-CO2nhcURKew&$iqd9(D!17^#$3AyJ+*1;^<Mvn4wRXNq~Iu;~QSjFYVJb6a{bZR$h7e9=C3Q3G$i`X&)O{g`E@6awZB'
        b'VG=}_xMx193JaWrML~fdAh?Ess<wb(Q$2xxo6*5hVXY!<VdNx@r<M6)^5<t(#nSMMoR}26^m+cTSGpSw<dHyQMmr(ct-K(_i'
        b'q(Zl=5DW&cl+=m{6rLvvK>Rl_6Ca=#1lRc}idBUusy0GDqrHY^urS)FfjWCB85)B&>Cgd`lXietdISA(}~X*V(-%tYu9u_%i'
        b'VyL*#Fr8ISj&v&JF07w^c-yB)(RX{8zu;@!iQ^{5D5www|oS8|Bw{#ZvF#k-=nQ;KHS4N@|D9n?$2e9xCV;I>e&j@HIeoQPz'
        b'LZXFTSyu<OQAiYDy_XM2KjGGG6o5~s}{b+Is3iBz`QF%k@2<A5gFU0)NQ}w7@_^HRQ`Urb6BnocdXCB1->ORJZm;Yge>J}9V'
        b'>N7Re(Bzs&kR{BrK+_uaP{>>t`@zO+RX!}5Js%>zyoV*#rvLam(OT6d-I2ebatT}>M*}&T@z!vT{znzD8Rw*wkkywvR(|oV7'
        b'Ws9Z@rQ^b8sk3Fmv4&&fxdM42+oRCDn=phdT}iFXjX9syyi$43<7k{wigJj_Bfc(iHURnRz=3scz0}2d1}M=w-;ZL4?ji0S7'
        b'~xLsIB`d!&>c1O;r3@qK2yx=Z9f+*gqPu(KX9N{SiM$1iU!94X4j0Cn3P__(AfZo}&edZ+qFNCz2jNxDSuqBsuDLA95$1HE('
        b'tZRJK%UjtD2&ld&vg=?x0H>aHf>LUVFIG>+3#Zr99?E^t6yZioJ`S>>(9IhHpkIEUVNqBwGW4?Z)u+ac%X?O;?TO*h11ai$u'
        b'ozJFGygx9sx1*A?GYKXTZ<0MG?Sl~=!$dm!m?q3GLLmC}Qx1;s>2=>qHV1c$-2UU<VbBH;@4Rj77%eHk6?4>ZIhA&bj5ka|n'
        b'-QZ{&t%m0LCypZfK=ufDEiB(mtIwui;NY-l$8@C6ohO57r?sQVZHI(&VVw^T=RjwRU0?E(E#Dxb=J>q6_<ND5H?@sFezPM*_'
        b'4>eJ!kF=8cGw!5Ig`S#n@tsds%XwCeu{*rzSA)M{4@#L?r(K(*Yf+34=Ou%b%eaja|_f5?3~7D`JP|_O0#?GQNn?j)k3?3+q'
        b'l`$^u@q26&N$S`>uB3|F3m4$~OHW^8OFvKHk1CU?6H8o{vD4S?~y~9u)qRn&oNyH<`n{M!`IzKt_eu<2jRXlr3D&Ikv+=hUm'
        b'x~XBgzwo3(4DnYJ;g^K~<a?~N{p5!(<w1qsi#5JhfGS8z7}_QeeHdUQMxXxX5eg3@i?%H(@;<`|*9KyakNnc&v9W<5$u?k`7'
        b'P;a3qB*S~kCwvYu8JZx*1DkJFfnE}wcw)Z49c<nZ$w@XiQI#;{M!$BYerBr<ZlAhmZkWJpE)0|kEebh!_@5ejf@7(ALp9@1f'
        b'Lag7f%yCSqDmAaq59Fw#%Nac~_Z?8e{d+Kd{!gcn-D>@eN;mgR5aIE%yB#I{6;a-W^lE$8fReri{3fBr%jfP;qu_=enOfBHw'
        b'aTIk8J=<Yjc@7fOetx^k2|DFdg9}yI^?GLZzdmFVf(v)$_>nams0layfRRB-cug|@h8gGQ)2yx-z9L^@>)*W_D!!riP^uKN~'
        b'pZ!W8N9rN*=|a#TrgS<QVhN`%t?zS%v=2OU6w7=1CMh95|i~=H{DdVM5&3vs7_8u|%0}SB%KigvUC~4iq|dM@J4X51pQ*28-'
        b'jbzL9(XzrHh+IPS2(=m*s~)YRXxyGFZ2c-$m)@-7*%pP?XW9bx)(VL9E-`nXO?re%iHfUOQ=Ce!&?enZSZy?GAiFIhX1_6&O'
        b'#$G1!8?Eyq?e~uT3TwB!g^~rhpoX!mK%5_6&ak@?#!As(NgAB`E3xJZpgE-VlJg1Fp{{jwl{he~9l-m21E2HeyY35ui^{-LD'
        b'bH~tL<XbB3Ek*V#r@2%X;Wa}6<CW7pQTqM#%>tbmoT@4NC2uGHX(!T&OYbKSA~84Nr9gq2=Q)eCo^WTH9E$#3FH*yia!%-yZ'
        b'ZCc&NBZZZc9i*#jxH$T_<vsn3Nc;1i&3@wo`VFzgKU~8;cTCEdZcx9Laa!agM*xvsdUHlkNm()^TVLIHctBmDpdbq&nSmpyi'
        b'@u0|5lNGa@F8drgn-<kNG|a`7g5g!ij)VZ5V}ay6q+<U-#5&A{8%(rbvxeb$<y|+T2tkklvJBLv?aXtBR0e=e+B=6#BUn_ed'
        b'kY@8d4iD50J_n(6O*lcFx_jX;UXS|-Z0*!SNnmcI(hrp+>|T_lS-<9-UtdSy{8Q1tU%eYGg+g8w^eFDLR(=QTvevI$QG7|b{'
        b'{j>45cePwhz|I-vzy6qb<xC@<kG}R}#nE6Sl^x9s3DMe{)=d0wz(Z_D!6;(1wf{NkGJCj{u&%SyT?c9<hCyyxubo@wsy`kKa'
        b'>=NdyPoO~ch#oG8e%2zRu%rXU8kF_?<7tN3fs<#^i;fBDJl6ZCoTsxJ56TSbY{#163~Oz<v66v(e}ZO~X*U#heYBraC;V~U3'
        b'T37mTWP1=mV=Dm=1BU>sddb`nF47=z1q*{MBk1*dALmyZgj!iV-p<6WAWY?j($ovWea3#a!wG*F)3J;(VhpEt3~8x^}b7{*A'
        b'HtGc~9swT$y|hcRDDL>!km{=*ag58_=s|WxWL|@jqFljkjI<TOsCPpKEv<8><P8#KGkhb;EKX5%ygPVHDgu>6u93yT6W+QfA'
        b'c{K7peyPuS3b;`au5iHLWo{R8oLgC|h*T>Vl|@aFFmR0y?tP9iGite3+)#QqEg4fgySRM=^StAN7KN&{)}zCLA~(Y~6$Lxpb'
        b'K5+;J)ZoPW34(3<3m62E5%9R`=scxBr%HsbnQfBFwSZ&Ho(9D*R%h>_56y)O6eVZP|ywN`_LDjbmM(Lp&mrE%<|JCtcq@Q<Y'
        b'k{+d5cfF!U8CxwHRVdUW;sob>L5UOT_K1}IptebiCP*mo!NS`D8F~Mc^}o`)Jgb)!7bLTIo^GBT#eT_4k48Kb=-`yv*$f(wY'
        b'`??X^0XdV1sM+($gTF=S&>%f+vJH<>EFQ7m;cw=w>(?5J*AX(boH=b66P}(d?v@xL!C7VTH``NGOtsEWEk?GSfA96Eg(?zsb'
        b'eo0MPK>tj6i0-SGW8|ji+{=SEI{&%cPv>&MjCVp^`CWmwtRLQ9VbXOxM}2M9J&Ro~zO7USr(^3jTI1LI?6~m7%nJ+0Nx6We1'
        b'vb%Itcp@;9nUj;Us3J*ibop#NNM8S{BI!*Qs9l#2dwWFJ#xD3HW9vrr_t^T}X=YVsP6sUx(@A~_Y6dY<Bwa>?E-Cu)0<ai5V'
        b'a{$k&*xSVG@8IC1Zov8Izuhr^Q*cfbKL~RdaMu;?j_op{Rras-(^`H?Kt4aAYr|1i`)ALm%2$EjIh)QEEgBj^O{oYN3be_qb'
        b'j8OY%YYX|Y-4O!iZz{@?QEI{9e;7e^_Xhc|hum&u@mYFoXV48^pOW=QcmfvLa%s1`*Fce`e;oRRFaNLEXSFC7b~jrn?!)dgp'
        b'!uhIKa%is#*Swc=do~?fQ<d;^k6#0EEQY#CFtVp4v$v4fAmJA3avbM<B>>er+O$egzV{6Mmp29Te+Xl`ZY+Y-ucVbu{1P3K}'
        b'Svxv`5_*Q8@LkNcrEoKV)=cTIL)HIlHb?laamc#laHjC!L%@*0I;#5Ij>u^~mv{ei?7jams&lRXdib`kj@&?3ZkPUaLyv<K4'
        b'qdo!rNM*N{Q)w4xQ!#x|E}_NMXMq-5N^{v*iP_RLFVlEvs;R8V8f*ekkJ7Ik;20-|m7bt=?;T+o%8yk;%%p{Sw94>6K|eZwC'
        b'rOghY0!5;QOAtBSo+bR-r*wFJEpLY#^z2?_?(9fT!)-xrJsCj?W01jTxPcE~e`fm4qMY<cQe3;8cokkI+PFIeH{lwfx9?cC|'
        b'np7LSZl6eoW{aka?bawSte!*eK3#T;v^Kw@j$!(;$^gn=XCzfn*^@70T*<j9(NBP9zh~EB+We#oh1@zhRSO9fCX!!{#Qk?8P'
        b'^7>GLDv|fI&4}->IT}MM6xz1tkWU8@ge^TwBYzaT?H9YeSnM<Qzy<5usx_-XU?IzkK+_vMVFUB_DG?b(OvZ;N6jhS(&`@9H~'
        b'&3Di_Da-&F}h4wqN4a)@^}|%pQ5D%=jg3u3fH`QqG};{NkowW?6D_T45u|s4mfkr#n<eRZ>3WeA4-fOSx_)KtHFZW4pNgSKd'
        b'4ry7XFu3*-H&P&`8GKII!n4V6;E;awX<YT9*miIm(v-t<wX1$z(5`lGu?j5lSiN*OLvR(F>*Adl7+!?lqb`PW8D9(i^n{koO'
        b'UoUuE$kZ&jB{iCSz`{@6tJ48jgtRjc{`=8t?w|<9=<Ihorc3$Lr=fP60k2tc&jLZ$(4xS|QROgeYsl+&ZbTDmy(Z8EM<s4Ow'
        b'_imRGzoc)YMln?P9<WT(`f-4snjmRiq!Yvkh1mw<+e4|aO4GuIa;`a@8Ng+6N(_aq+@GXLv59^u+LY(%)}=d{UVZ&anOa&7m'
        b'3jQ~E-mdzS`ig>-TzFRUIay57k_zI?p8cWhqB*BdTIY3PyGg`O)w<Cm2Zc|knfca!D{3?@d)of-}^r9efXJsE-9!vz_`Vd){'
        b'c7N(SZWH4?4l9F!_;8&QG}K&h0;c``DQr22Ps5A<2ja3kjtd%#QOR-+71S>g0P<{h0wZluX!XOfMXVC2LdGo>D$)O;x9PsFC'
        b'Tlw0u>v^Zt-;Nvoe!#3@KpoVP%YY{YN()hKPrlN}RCGIO7Sj3o7!ERT`-x(@@?$Sh!pp*xv9xH=($Om}p@t46I_JMa7dfBj$'
        b'UGy9k&`98aLjsN!Ms_kJsCN|?#e);ci{pXp^6mYOQDCn2}zN0iZc1Ck!pCx4c_Hr{1*v)d8E3MA`XQ`ZC^*0Ngh+xM@pMQDp'
        b'y?fDUzLA<H1dpP%cGq}=Jvh1DIG3Um246faiB9;`eYQZcYDZ$E6kGnsBBHk^LtXpx2SVM3{c=C2N~hJGe3$;))%;f)&m%Xm&'
        b'oBM#gg*?sOVk#beK8k)`LA|)<RiuZ$>XnF{M3K%Up6s{(nC&8mePCo`-!V5cYa4JQwlRay7DOb4Legig-q^iz8U|kevZ_c4w'
        b'CbF3tGB`>bwd|H7RDS`xuVG4)!bVMXTS<y)~D**FWd<D6jW$4zH3ECQTpz%enHt53H1b>AsWGd-nKMZ}B5sUzkyGQhdGt|MA'
        b'nN$EEZU6j)jrE2oxk)53Yb`<{vd<#c>K!iqedXC~>Ah0exnkresVWCEl4wKuj$P~*<~Vn?bOa{a*&N|s;WEG74y6P&%s;J0q'
        b'J<LUjqr`l$;v|wT{L)vMBd3UH*Z`@xX@0TxgIOVdu{O?eT+|qEd0~IaVw@RG?jv3sZNihard#U}>b*4^M5+rW9kE$hnYA;;n'
        b'u1S%fyZ&xQUv7_Gqe}rj@27Sk`;#|6XiDt2NZLLS6@_^|(W2}dEmyQCTDjj56)K?X2kj{PYqzVRq_txBpUR|TR`_!0|2`0Qa'
        b'6y(DIZa>th|%^bEV(l|x!gM|rG)-fQ$&h9Hq}~{T=aamnNsY^T2Bj#(CWo^+>>KDN4k>ip<nkGv?O(7h=R&*#66eO`IfPE<}'
        b'~Kz?Ogus?=3bG%9$2b(}4^h4Xz|gT4}Vxf`VOB9qlOR_x?RN4zc!6S0-=GbDlk^`c&pAkcN9qgehfg7ZUg=?qX^MYH=+e;o2'
        b'@Gmu0k2Ay8y^{YZ5lib=gBRCi#7sXB#D+!HjIrl%$AX;S09P>)HpebBPzt~AEs(()b@ymfFxcZxr6Z*Up~!h%rB+qCMs2}$x'
        b'l&EyN_6$h8pG@`nTHD%?PE$xQjKi&MO<W_hT<Cpl?OO58bXph$=wVD&>22x3UX_6Xk-@En{M+3#zyLP0tAC}(ICdU`WJ%&mm'
        b'P6lKg<eTtt)xX0jylvkB&YP0H-B>D_yS={yuhb1n2g|&F`R`if_L))mnAENv;kmp1GRZF%UDqV@zuxZUFKbOIP$rE78#$Yao'
        b'MtdXN|AT&D|*n@YO|xD_csDh6HV`Qbg~K=NOadPqte&%`)1VoOumgs4VL`37m9D>S^aV}(){mER>-oA8coIFu~Qi-R%{qArI'
        b'NHMR{p%=W(=D`ilmb}hSKbno3C(wdFb6=$0+2RcZBh;f}8Fk@U7+M)uRBk{9UI@M3-}A@f;;OJq#NP{ZxZcGHf0+ny<jVudl'
        b'<gHawTKmW-I@K&`!WTGZNgiT$k)hTrLb0H_GG&H'
    ),
    6: (
        b'c-oY@X&_bq*EekMv)4MuG0$Vj91=pNgd|E*Ns=TXsbp%RL`jk)Ns=T<k|ZKYlBAL(l~j^S5|SiI()0Bj{?~oo*L}Ts-t6I=z'
        b'4qScyFSxW;3v%l(O{K4{QwO?67H2O2%2g{j;#X5mAPQ>t$lz4K{ItjX$by&b3Ft8kH3isLF;((YI6Ndk!rHN`04?}*ecpqG4'
        b'h`*<$*Tvc|$>vfT;?H*`&9z3zDSn>aoD>nA=^3iE*o!XVMOBXlH!hzPrt2@p9~->hi+V6jR79R$(lshf6?*wwNBpRFr>0NWJ'
        b'oQ0nMZuc79`G);)`aF7b-R6w|VAlL%w?)5D(GeWtvZu?o6=hUtFX<-(X<(;Q>GN){gj9Zy9KVQ6w`UO|CX^UAX<DA@Z`or2w'
        b'uHD}O_uJA!8#%;D<I#X}v8}io%WS@!M<1jVN=YKJ&ufGXGEbr_ZVBXDeP+^20lb<DMbJLfGVYL7qnvq_7jtjOM&Kc57b!~<Q'
        b'B<N9sY-nH|_NL&e@uw~Zl+LZUq!{TV@6up{$UGMY_}|WX&SmP(h(t0ebcY^PsXWc08A}BNQ`q9^E6vNe^eRO|a_|us1kU$E3'
        b'q+X0BbUU%py~4)8f-5`$FpEGsuL(k?sO-|6_8({23Fy2q+z)~$F9)e-^M*l<5!V;GgyG>FOO?*7<S^W4|_(0IpC;e^l>xW!<'
        b'GM%$|hu=i4YA?Ym(qhmHd9m?!gEjSoMGelAGPN00`R4CdWY%_bq_2@)o-W+~Srq;!NMZc@hw`vCdwYF+SsbopFw`G9x{neVz'
        b'0lcvQHI)!@#%3_jcQ5`ykzPAC08nD4-W@BuL4f^zblqvX0dDw~lBy0OmyYQ(t>EJn|JpEvLiB#LvOPeZ9i6so^yq|%JiE0bg'
        b'}SsL)1f?|`c3n(Tq*iD=nUeTAxI3DT!$oQ$cnL}sWpMxysiddX6B%{U|nrY`-6a*$2_g-*dAV7Nq!*IN+bf7>&>@o|KJS8hR'
        b'O!<*CD+rK1x{QK$p<Cm~NY~p6z_^abZ8kF+xoQdcpWtz&K(~Y4h)l+jhXYJU#f`-bzqE`3qj&K1LU3bCr8Cezb>k=vs$(WwC'
        b'=kwCWJED`556sCJgqlS(4o=W%wnlG_kp9>p5qMUzbe^AGm^!hW-&!?j&dQg;@T1#T5K}<#F&;a4MDK`8Ra1Y+Z=wGGB9BN;w'
        b'~G!O621yMt05&D@f^EAWgwY(ZETHNmi}h#-uGcZ^F3nzn5bcmy3Rfdzz88EGBB9(EyW@&>O}`cfJgQryugf06bQU8*(8@U9p'
        b'G7*eOkW0R>NG-Z4zIhyWXCDc3$0lVRKT8yXHId|^XKsxSE!0W(+XGaP~KK8)ppxBEc(dcPLK4AhE$g^F7B%>XHZQ%8jv6A^c'
        b'3#%$8{8!&J&A)aP>5`XgjeJxZq7S5-bzLrb@2!DJpoMy@b9F&>1J&IG9R5QOzkUD2XmJ3A>wNx3V`Rx`Cq`($aE+q6%3!<2A'
        b'6RjG?+hKGTb7ij5Q`my@#e^W+`|Erf?%moP0gSg>f&?SG#xxEzy{>oxll1-INwB!V{R2$Qn~EdM;6|gVtm3Xf@Kc%nm11-(k'
        b'~E<_S)r24ByUN#ViKwjNP_I{@kvAuG~Wz}GGiy5r$FM5dr1@^?r;_Sn@fyjfOiBzzg>dhKRVbKm8nC>l`3o`_}_G}cxjwD4X'
        b'J8&_7ghD*5v%HgJ3l{O`o4BoaXV2d~n-`d?}#zO%w*(BeW@qjj;D5)L5`xllkZN^H#o&rC|7x`B`%1&gdgVe)pd2Aj_B?vkT'
        b'lk3*y8e<2lqIXilq`#$mFqAJJySy#-2{m+PXYGa*LBnatwtBYsSFe1rzWU7)T&NF>5gAb#37m<9HE6Zq8oZZ!_-ts(uq&^Lw'
        b'eH5)jM?R^Yr9VlBZ0G7TRS5k~&`s+M!Hr9Vf@UQNDmBnm%0`HkNU$s1DG^pk|!@WKx54CUJ9+ro$fO*C=ldB=@0*yOYlC{xl'
        b'IJJ~w8aoa6n7(LlBk1Y1eL{nqt|U!?<i1BlfF&zYgkn@fX$R<!ucTC=^>^4~ifQQE(8}}(zOiKzY!y{O&zWkZpy}vl53)oW@'
        b'P%RqUBl*raNf6<G*kbsK@i3^<Wx^$a@*!>F;!(-_Q8nw{Jj*Up7dQrG4XRw_A*&wzXF)%+GsIQ|J+bRF|BgLlfm74!b9BOz5'
        b'fQ5NwRkd)~c_|GaaI}-x-&Ictdcr7q+CKRet_K8Y~JI*>gblbJ=ei{PrG7qe1?qc>s%X=WDhG`Oryq6x2CRm88J6-EA=ic_O'
        b'APia<%i7VLsj1}P>=_r@+}p#D!RlVSQ$kKsRix*q7P@dAn|+B$g`R0tRNvO)U6pC&e#onE^bAaeW25n>K?s+TxS)8vDMG>)p'
        b'57=zF&wV?d%Bzc5cB0We!3O8Us4LO<cNrE-@c@ua%?2M#g(1Al}HuSoi%Z#TSHwA?|-QxsIM%f``1=Z~`XvV<yaTw#gsrDQr'
        b'3GJ(x#@TDMA^joWR$^q_DN873prb_>qNIL^BjgvZT23=nh9|N?M|k>7q8kYtgc;WWsR~H4EVHH{ZnDxEU|F~ZfYokSYtg@T9'
        b'w%SlGj2e^xf|7@``JTZau?rtql#sZH|;n|v%AOqCTY*0u=6DU?ZrBrtD=R|9{2hYs`YSJvl!!(zxDrPH;r*LxJo!(XM<HukT'
        b'AmpojmIOkKbsOmiU3L@4|Y`{}>MUIs>^pp}&P7ojZr2A!FgdB5@`w&*TnM_xia7)Av(U2HG?vuCXBF?$lZ_uvgz}PBZsbIRt'
        b'~M&m}>csZpP=$!vSr7SH%CRM7-4wxN#}Q@gTw9)a`u%QQ$ndU-<`jBAQ^u|Rs>#cWZAe^-Y#M2ZNL`0&)ANQS|sTsFAM*A!6'
        b'D|7lJb1IeYKL%d9f-r}#&-}`$G#aMj0X2BG$F%W@~>ns1Tz;*5k!tcndMhb+Jo3f5Gb>GdeKxWjItwLb2x_pcVr!}Su4CC1G'
        b'LJi!N#`775NB;6{CLxEF%H)@Ze24ayB`alMN6my{I_4;E05k1qH5N44eBU6>xKIywLhG9$0`@w&rb0&YPQoC_^DIxH89V=r&'
        b'd}5P<_mylcBeVR<oh0E0X?U^RUGQ(t~IBi@la_g&BRKs?*}~ld?^Kj>!+!Z6eudaP6Wp6#q5Y+Nyv1l6WO{;TY_*@rnV}0C+'
        b')huji_IB&rI_9aZef2yfg1Z$X2r45Q0{oCC5Q4jiXdy=mKk35DbY`c^Z-SeYGU$*_#(+3QAuG4vRo;NF}ob4EHNPFouyS-zE'
        b'!z!ClQ9IdFRaAfJSv_Fa<|pmAA3Di^9Rd{uY@p4JPFd;z7>Lk0{C=Tse2Vj2(r(F6JYK|jWD?APR-%7lsg5~QH@vG*h|h~MZ'
        b'ID+Ib}r=GE(T0P|hK<(ulc@B)~ufvGO)9$qlQYbF%bnhPd`nTrA0LbpmXiW!?h3DVjV0POiNkZe{6a_X^vvWtekQ~@MR}+TC'
        b'Cn<<A@ANN^f>NK&R|-UJ`IGp-vC{vHJ~$7aOPUPhQx>!!_`jX}mIC+e$tg;hxbCf<KLt_GW%FdA$Ln|&K%2s&5=BUH_ZM-5)'
        b'O|VKvqAEZ&r?<Kc@-za2hH!(i>*Lm(b}WsP?&qPvjNIhn)bUw?1!SyB(QDEUpkNJd1&4OqrRLX7WgFpYSRK2X6JVXoPSJCod'
        b'^B%v`a+6V!)z_1Dt%}Wkw7w^H2@U?p@z21zs`VJ@!EQv*u=g(p=wZaiocBM8hyej~ng54^H$V8%fe#kI_(KWmVEZ`Z~=}<3H'
        b'VnHTTJO^ouQcY|L>sA*^;S@*&-QvPGG6*R9A0YdmgshS6v*SsAHA6lrEdfi&3`c4`9GguPb~)8A0fNNNgNx@6uX3=(keOs60'
        b'|@76L7Dt-O+$AJaLu9Kpz(K2W9+$jX2x2bMPcsjy+IUMvZYo@V5^Vl&>Q&bYHE1Jzfm*0I25wu&gUp<0`km_BZrI|`4fwl0m'
        b'<euJZsD5!qW(%b4{Jq2gypEs9p9cKez4Be4>9|>N67<*03@spFG{5u+Hr(rSWWZog>|q)smro~Q3j&>{u4F-6QkDikR6a7v('
        b'gvU3Oc5X29Mba0V!^%Qu22SYnnE{mAiuOkUkP+)>09YS>w6!48ocfZMu@_@awaAm?nMkW3gWn;UFH!As@%M%^D-HA77HO{Mn'
        b'|s{R6Rd@MFr>&oR3ohjhXc=7|CfmwwR4p3B0*yC^&m$iBd3(sP6U`WLngp3Nu5xMsLBpd5WJSxCT{C^@Z+J;nChqU91!zc<!'
        b'8BiLgV_DT%~?-wTE2;3i6i2!PWygUl(=Y{UPNgBi1eY_AXxqE1Cl0n6#8LdT)wdXuRkgq^?uQ5^j~CYVMs;__izz<cm`sTgo'
        b'{-|u5Xrup}U7r}4x(o_kw|GhKCmjy8&&!i!=s{Tq>gf>HeVFt=Nt~hd_Sxe}`ZOj|E^OYErQjKA;H2Av>hU!CWkxafK6bvM&'
        b'%7J%${_=egGE1{l9!8r_>~n;kXsd6MkXkiy>~GbuKoAYOY`5MaNn*;#DiV?Ou5kjuR?nrH4fDdDm9n7t;%`ks%zk=rcO-=|&'
        b'DX*sDG2{{ERBV(&OxawXcW}XX)C3m-lhFC2e!c^TWPe~W;4W3fqz4;L@U(YwN+stJF#-%Y*4OwvH+mlU1Z%s&^+8~VgZidKf'
        b'8(%zTNb?55|fGUA9cFijxG`e?4$t60Eud?k|G={x_!IAXV}8v2c*h+~j`+qOKY3=3+-prx&r~T$gN9evr2?E!c@xyJI7d5!g'
        b'#iIh98!xA0vg;ZEAx2M}N{AWM{SrhR=R`Fv%gDaiM%UaJVrQfbS=3D-)qhsd^Sl`mkemy{5x>Pr(Nj4LfPAdJ&<4u`aThR<3'
        b'd=h&f46LKGO;k6hvGy5=!RXve%A2LYBO&THOT-qN=LaspUf^RV9RJnu1%5&@`FkJm2mSAG*`N!21x>w5m;LyO`v{Z@>lE!wk'
        b'<UxI8y$=ISXp!Vn;BVe`O95i%ZvDmv9r=!3GK4%%j5%l-Nql0#20`&S3y2$EHIEOfir&8(gfx?|3l?BML-8e>F*tPfGo(B?('
        b'kcfw;KY3ix^dSd1{i~tfnOmrA|_22x}RE*39@LeU9>2Q8%jP@XTeCH-sKF)seT*H!7vF)!O6sRt$S7;#>lAqUU?K~ZH@S}5D'
        b'J%ij;BJo(b4h`;PiWJ$PR{=dLHM8u)V=g2*R#z_-qT7O-z*%Z2A0gPym{FZ^bgumOb}M1UP^2y%$ETZvFL1P<g35Vk)%EqoN'
        b't8c{KE7COF4cW(q=TU)XjwxU5i!4+Z{3PiI*D3nJ&PvI2lus=P@YQYZaLrD6QS1DZl%&%mUcq}AC}xB+xclix_vpUV^G3T(;'
        b'wv}rB4Y`dI|AejIAi5!z4Rq_nFwDZhK7zk<+6JZRlcD2Fo)dqoVg1?Uo^`U14_N;=`yFdKNDBgN}z5*15$VB--$ZHW4f$U6?'
        b'_i|8t=ET0&P#BW4T^(v(D7@x_v~#BNY+U@#qW2S7vxT9;k!X|f*GcZfK-Hz7sk69I1fsOhf1qGTKw<y`E<$H5j9}cD=P@tXU'
        b'vcLV0iLmAO}uCmkuD^r1k#;r&WnK3<AXdLs1!U`Eeclm4o;3Clc&^9McA;np<V$n?0JMFc<Nn_5CZj*>W%!6F~hg73Cuj61u'
        b'8?w&PO{)PW{Z06b5M>Ih%e^by+}3U~Xz!TN?#k`RT_j!2Q*`VFoj#xJ3GxVWAlzXw@yMkxGH|*U_J3BAZ`0gG8zzyAm%bnq5'
        b'(71)e&C@lPNtXj_;h*m3ht@{^p}uC(O8S({al(c%MS1Po}<Qu}Y#Mi<|nyB(NAiuz&y&Dv^q7yOQeD)9sl-~ZFvpl0mR*6on'
        b'ZO(C*labVJ%>4;io(mLZbNSmsA&j6*%>N>9&;TcVPVZ2azzXZs>t6jbv+S)ao*dV;HrkTxH=nd$Bzsjv97UaG68j66b0mn>3'
        b'h*?;E-WZJ!guLOUfXAuu{6kP~o^^wUxJ{`;2$5b}Z|cEFMEN5Ya1Kv)vV#mMC+Pqvl613`WilUKaEGU(O;O80eplXR73jRFd'
        b'_52>OWe7}U~{(Do(nuTT30df)V*c38jRXL+Q$KR_g6VIsPiPdsxdYC;z7{AbTAgc|Lnt`nNV>cJ+A^xI@Gj;L2JR9AI9Jzpi'
        b'YkSJZgERpeLiJxdJkay~LFuNXtlZ5#;f0|4l*dj|)!HP<w2WxDtAm#oej{f~^@36(DRu-JB9IxteG!3^}I~VkqcTpP4Pic(2'
        b'?q2ZLsX0RSn}TFVze%lg;FEa;nirIQV+yF+u$VR78l5MGE3x-m_T^zq`xaTe+09Q8ob5mrtz>CRkoEFE+|d<=LT#kFSr)4`y'
        b'VgL|JqPovXMK9Gjrr=`gC#}ll{^+n!BXjPN7U_Tj`b2WTu3|g5zabjl9zHbcTYaSl@2=RNS3;-j|yTcLO#iXRCLj8=yQ5u>;'
        b'cE6;d@pbN0Q^=j-F<^~ZM;djeQD9N|m6kz#m#0t0l8*Evgl2UI>2NtnIeh#W86~Wx&#Qp9^f~DYQ1^OaME$*G6vobQLEKe0i'
        b'-g`sR;%Tq(%^=X1#~O?kyd8>7A@n)`aNP!qBKz{$HV*(KWDLrJS5hiUZ?|J0gC1v=zr25tO$(Pf%)Z(V`uLNY<RBb%V8j|?z'
        b'_4N)(O%d`&m%*y!4e2<XKIZAmdZUr5VB?sQUP!4Aku|u~UIo%}u>zWNsS%MbZZ)S<84DA6ABUQ}aYPU?%l2@FT=pKA*!2f)4'
        b'YJn}BE`&uM@n<^JhkAy@Uv6@J*TcHgiBw4ZR@%L@jQOG?!tN`Kc+A?P2i+A09F%f84O2n-F4NQIQOo->Td^=GTd9Xbw8oeVD'
        b'VE;TZczg$w20Zy8Si8WYNB>Yi@zNoGsJ`CD>X`<UfJ9C_$Lu^En5Et#fRsEbpVYTfn{yYlH;x-2HlWC>rSb{b7%s;qy7xlLx'
        b'Vz9t#p%)Zn$kP%opqnz8UIM|pXRu44*3(l#8=5|4ep3S%kK|Tf0*LC#SBYB4wyr_RD8aM<3S5qw2`s?2-W|RX1S9Tw5|dE;O'
        b'0oT6GJ^^Z^GczU;KJM@GPpjAlXHjk$KyBjn0X`iTY)EdQn4HiuM5^(2?Z-cO<iD1c8;tmwp#aAo~E(AWR>Pa7F2$$??d33zT'
        b'!FsfhAk-8o`dOw3j~Yu-h2R3)`M9yGsFm|7%b*WPGbGod$l)E|clt_go~=1RAd2cGQDm>t|E7q2rtBdJo9zIGrT~X7>B4S>R'
        b'|k+gcI4eMdearp%k=f&|oh<OBrUHbpK1rFY4v2n~*{Gv`9zZ@DNlaF~+VNrX4Ucj_xhyL+Q^CS*DYomT}s)EQv|sgY_1w{dv'
        b'?+bS~b@^3qn6%F=@HPw7D(ktt&1H*@284z&w21oHjS(fy2GuUR%q<KNmE!HDRDEPguUjgj;SNSS|tjO;lHE8(VM!<nQZPOjQ'
        b'7U;NZV8{!J&pyc`+%p{7#X#Mf!F~jn2RGAL;38fxj^I?<W)cmFSGuQjA&2L-DFcR42A`#%&tpe~B{)9{3||Drdy0HzpfBsio'
        b'T*SNeJeo{vTr^i0_%Oy`v3#6yT0sTLA!jzOa*YhF<@#A@47!I2*Kh+12sVy`tiq75R!NNx}gW%z57$8AgnWJ(P|j_KJES)*s'
        b'{Q@l|Z55V;?ZMs(k9-3&dn~T&RTxyJQnybkhv6-AjSN^exenX!z=NBoUEK4W(CzLfAjt{DHyu_bxz;jc+?2c(beK5&x0a{^J'
        b'1MW~a+|F>v6%fj$LU>I6_=rMdj>2ei_BwxofEfJe1UC82duVyOgVZBIO{1^3cIQZ*sthd}XWD6+hJ13^cw@rfY#sXg%!g^cI'
        b'#<IaG0;Q2I9hzc?}MsBz5blM9PeXVr+0mazn-SUMt$=er2z-70^Ygur)@3WRD%8lE^O4MJPSdjPX(IuP-+B-YzIQ_SvqD=*-'
        b'#{?jKk&hl323K+~)dA0khMpWI-8{;Y6zt#ggcMxk&Y}KRR2Yaqb19Gvi8Zl(L{Q&3B(cb7H)+Zd7SsevCQc?L=jPugG|Rr4L'
        b'kjQTuOkch{*}HON-tRSjM#h7q*qUuk|#~QT>@zG)m{STUD}(j1G-IDrpqz5lIBNY?EA<}3R*u@^E!g%)wF|0!MM|8<S>||m+'
        b'A>ZIkz~5muWXTY`~}+nES#gSESqvjGa>V2tnboGrxohCGBppfoAUNlgOVZ_NX0ll;uWbpv&_2c3s#ZST2$cJHFrCNki+4tvu'
        b't<W#P1GC1j_EJ5dm+CF3?5GB<a>+5@7s%Xf4_@yRw1cktrVBTCqJvhyexV&ap|sX*CXQwv_Q)p8R7GyP~oHdG%;p1T@`#Z>f'
        b'3S_v4wzXcSuMel_`&7EVL)xkA>Veee98J9H^07IEKI{^x2-u-0`JNE3?rC^|2t&)bkr{%{06vSF`C`N~SO&|I*_lgOF-_Er2'
        b'I?%rVYKS*;&o-S5v|2;!1i<;XLoydqj(t6o4DIppVG@w|^43f~aLyN8NM_`-BG;aR)fUkWIxu9`SS1gw_w)r+Ky=Xw7hY@&p'
        b'K_D1-SW(x17XmS6joI5&+=G4Nk0A@()|~dNPttvtXpa*-*80Ukpg>a&d+ZkIIhbUgq%w+B$tEW_G2tIB(8t9(;9YnC>^4p+w'
        b';Aj02E6cB>XpaTWlu=i7lxkBw0M9)(L{r@e8|Gk^2~#g@A#B)qDwPmG}_L2bQO$K8iy?cFspZOx$wB{4oWEjS26$D89z_`)d'
        b'kfzU;130PhduUx_|!(RKn5t#e&31VOf^8aRXmo3e(WszacBA#@a$E!8Ld`u_M43q7`-dw+uh9redsc|lsgT8<ZLt^I6$;N{)'
        b'(AP;75uC8P=;}x@s-|p(L)q{egxy{C)6VA>BkaP&@qM%Z@W7;^G0ahQ2rJ!l+c&-Q}2~EDk0gwGQpF?1@gte4`G|^Z+e#pvr'
        b'^h5&2zZ05~^zy>egV18{rr;k0@H<luFNLQv2SR7Vp@s|7^q}^hYPcb6(_v02K$3Hq<~-Pue^`+9&)>{O)*KoYV{)v#gkgl6a'
        b'c?&yTbJmnf{$d6Ck0!s$~7v2abXJ?M>>Uj*;?d<cKB+c(${beKMFYFFWvz-%~C$X4^MUbe2J+fE#D*sm2dQT5iCE%&;WW@OJ'
        b'0#2$MeQd5nAj@kOi_~k9#MB=gPHCBj8bR&qJ1}d{S@(3fFA(kHSW^>YwrysOEQi$U;oYLY{hP-97!fEG*vk;IKB#yLP#dfqD'
        b'9dDO~Wp6*q~G$&h@z4h9ZJDe~gL&@u0Nl72e*W<r2z(tQS6i^>EMs=jKTISXc+pGU|5^Jt&<BFK7FgoY4%*Wz(7jHFN`4G8X'
        b'ys}{$mx#R0~SfFY<Ko@|zWX$>X;PUYK8CfXYIHD>HmW+w@c~I57^&=Z<+N-ZlheBZ|Rss|<bw&JOQn_v?jT|q&o^zyq)AD7c'
        b'K$Te|s>CdIefR<tf=}8pfHPW`+=Ir*iXFzlHP7G?hDt{vGSX%G>6Hm!&xX<ZgJdLGTRP4QcIyK^S)eS_zi&E?t$&UVa=91;_'
        b'n#gDvioXUN28NbX+kZ7@jYchm&CDXin4zKgK?hX-DKjnb5QA*p)iT9pq(v7uo2yrFaeR-OVzaT(#MF9WHwp{$g0z9U}A#Ox?'
        b'o$qO~Ogi*N34AfNSP{GjCJD>R*4RaLKSdaP0^$PLbz}5u`Bfr_zBWNz8aY+*(5;v-!R74ldg4-0=0P06r>PyZ$m^fY&CsvtV'
        b'Z%VDE<eb-$R9SF}5}?2!(I?dGo)Njz08&!I3U&^B{Dg`Z+GbkDLe?LG=V14!LlcGd=b`b#{*$-8h<qIE&(&R`7(TY8GVSW|$'
        b'7ujgFGwmlwGOW7D>6=uGl1}10oo?f(aG=6rUK^LpEmpoGFV*Vw&kc%ObCj<p0QFob|wWlz+IK4k{1i7&~Z<Q$=J}JswE{=^o'
        b'8$+f#f%8Z$=OTthHt87vwl%dI>k1%cw)OWa3K-w5S7oriZfKny8%^$7>inS5ve#kbPa1Re7g-L|D6i?)rwy<%=24#?w1;jsX'
        b'hEe&bxmb{5Vl{l<`y)Zsdbo#@6P77JWxT;+`Nw=QY1(x%rZgaOe(dM7vdZa>xe-T$K&=aaIQC%mWEVI?+el>a9!o}bQ(Ct)1'
        b'F5_`kuF<4%k1I{ZmvNQ{&B-r2%37a?MyF0tbhOCwa+E-}oVe2?OgQHWL7>vxRmJ#_~Ji2^t%tGWP}3q~O%j0)Dc)ON^4h;q='
        b'5A8F==cO-F03&Y{rhX!5Br`67koC$}Eo%OL*%H>HY&RskY`uNhKz^W6~wzr9n7Mv&~RU!CT~ZRL++H<1aTr;(e9DW5Ix<RW%'
        b'E^~8n~)XsA#=xznu=yKgk?2?%$A;Cp=v2%|qNi4f#vIoHHQ}ZuBbdEkAPNX6$-txC3=Do@~t3~4--D%Ez3`(XAMaR$tZhe!k'
        b'NMO$y+jSxcoG(>g;+UluYnK8rvSdVC53{6hT+Ltsn(v6&i588DD<h=;DT2VgbvrI%l7P+53Km*U`<Tf9yw3LJ<wc&&Z^C)`u'
        b'}~z#*_sRW_8KLpAW!U)+Z0q4t2k-M!E%<jgf|5#j$3|BMbWa%=r|1!pXSvffx5pEF2smqUg9o06$hASRJ?9K*a{q*CX7uIYT'
        b'lbDEcVRuGNI79>Eq1z6!IM1<-Qo8a4`Aj5E=%qDLY3Y3JnF4+%R<Jvo8%pwO1SfRTY;<oTAZVq1e|gh&-Qn?ODhsesIT`UlC'
        b'&t<!=yR!-!=`)?Q3fP*9pdX80}o@#2_rY@yCiWvETQ{D2o^SyBu5U~u92%M{uK^*)wW!M>Xxew&Da)3<_n1I#!wM@O8(zWVG'
        b'%Went>{<)e)9tZtgf|1dZ>bWO4m?v^3cnyV4yH@3GqcQUJpP^U^Gavj)Tg$=4X?ITFWFcMo*O|{rC%;(~UI7*T5W?N-clvao'
        b'<MOfsap*tSEAD}*PH{&~DJ-Zf{YIdaa=JxMi-R%SU2pQTaQB7gHd_k&GoLfjTo_y}nXv+sJQDYI019ih_mddc<{`CVH_nrbd'
        b'&H*E@Z>W$F<yxA6ZJa*9eJw@mVs^X1MOIpbuW6pgb(poz4B`cP23MX%a;eufQDn<C~GJne4PXKet|)gFyQZZ{Ra~-c}fU<f)'
        b'?vfSw&;tt=g~wKFF)iDp$s_r@NeF9iU@c_yKh=Td?uT4Dhs^y;lO==nR8l3In(3#I{p7zDD2oAce7ceL2^Kfq&zS-QsBc74A'
        b'4I!+3Imv*N!GDp^<`q7Ak2r+$0EP;O0YD0XaH^gfz!kNwHuycV|ZdZMkKOQ^g5eh!&TVbPT)AWSU0dqE6+ce)+=%!}+#ZJzB'
        b'kZt?!5n8!sDk&fAJ0QI87S0o7osirca30eQuu;Smczhxc$(!YN21x%Fpypuy?Pgu+WRbDVDI@++BT)*=3P7c|<Rb^}7imc3s'
        b'HUDvg-H)h?_TWD@W7!TE;*Wkb3pE?8M&}5jr^D*$vqZ`7D$qO3hvS`>ubK;>p?l0C85VZmsh=6lLFu|GkNpgGr=<A5=0fU`!'
        b'B^{1b4H1RBmGYq@UN0s%EAWq>XbXgn=Y<zZzj1yqM2_ED#%$iWZgpLL2=OsfIQE83_fyj;KI-QkreX3uZn!Y4>rXiYxn%)Jm'
        b'9z2Ty;N|)n_;~5uR>;I8~H}Sfe$fe3;do!?B}5dPT-YFBH9UAauJ3hDl`gexpHW@qBd#x!NavrD=TWJUlo=qn`ZZ563CYO77'
        b'gb70`27pSc3)p18KS7r<g})q?=Euw^Ndm|1UkZ$T>dyt5B>kis~<Fy#g*NIJRfnKmZtSxE2V$A#CMvy@rb`QY%vtrXb3KP9;'
        b'mEWV2!y#*ek=Q3^}Pmi(JMndb+Jg;?#Yral-Kb;rb^JF_K2n7cPudSe9-hx!$40K$=^MU+qt8H(WFzVQmmc%nl05V0FpSlm0'
        b'@}@d+5af}&(+ICD4SPmf%joOO(g2kGGq<>e0mro6oA1NoVaHEL;D;}N!(`C0yh)crzyHevEZDKibNy0~HPc(e0^RjCeiRx8A'
        b'5*D9R1&<m`7^-1(~`HNFqwbr6Am$3wauw3!QihoQ=28DKxCuBxLTy;1aMC%<?O*l=80-f6t*S@u1Zx$+ZusJT|snTqn_2x#v'
        b'1lg$6OXZ^_E;AKw*@dM4vnhi;c^YE)zno8?Tna#JxuhTv(|7ILqJ(4VEvzvN|yQ=5=;33tgUMoZzA1-ZwXP^o0Cvx|D|MmUo'
        b'Rtsef@)pPA~&`Fo3D-F?FIM6s7^R^~$%Qo-ket0<0e#m<nxVZ3HgGlU}EJ73a_g#-5OmTD}>nlCu79V6ez*ga;*Xz?S3#_-!'
        b'#QH#8ABtD|2lEI`^yNwRhP<VXrF*9^(StD=&@br!g_oG=j*e5tOS`=JtFZ$0Sc6cl89R9yu7=7E<FceCAAN|oLik1tN97k2y'
        b'-dj#hDmEwi;StAQfC!J}3CCW^|HFpOT}?ruG)kou>QCeeE=296l4k1}FkTXVtqObgi6rXNI9Xpk@dgY1JdNUxu>Lj1wz!V_Z'
        b'v?PQUjQ6PNBmqgd;#*(EvucOyWvsPaqKy8Q9zOcPiFmzRA|hRH({_V({t7*9h|qeL7q)Ph47ikPx!)ld@XrvuN4Ecjx!K^SE'
        b'Y0b<Tth?c>Mby&P4@Y37TZH`dW2yxU&1)vP5V*{H$6V9gnmgdJDMiNbd#>UTB|Uv2!i@*mumcW}qYC>)?ItQ<8plkHT7K--&'
        b'oqp5S+fm%<I-g4TVZp-%2x9fG~q{IiF_MHHvcKof_pJ>xXqD|2qB6G2UHeSsna;EtT*9tH&Qk_EsIuHU(+>bk@zb228sxt_C'
        b'{3$0#o$^ovlNo5_z0L^1^LsHlrvNZK7jZf{JLW$=(C#Qy<rLcwLSIi5rSo?B=D;QR-<Z;I+bKo^5Epha|d<{@t!e?WT1{VBj'
        b'$JFUi7ZgJ)!j;DhtmBE<KA%F1q3$1f>k5FlcIz1-<g-JXJZg}$`OaYpv@#2tl1fy#g6C%t1;NkSvmd~{!dDWKXjPGv>(2)X_'
        b'q+MZF=%PA>ITyErSH^M>;79b;E{XnEe*jEflCT7*eLzgHX?L(#ky7aa>HWPJ4CXVHXk`4L3X?EE672V$@AUis5Dvb$1NI%H~'
        b'76w;DY~gEw&6Qoz|X16kh3c{5NvHfgja{#Te#)!=s-M=IN-_a#3sE_(B`NO64;<JUN(l+G?Hu6mqAt0w-lj)i<R(T=3%=NfF'
        b'0f)v??06uPcsPt8@pLH&(w2KmU*o;6xPM4f&2yqG$Asw_Wc52V^pJc<RhMV6y1`UUm6pJhRx#SzmR*k_^Lx{E?lzIXPEX;f~'
        b'zWuZx<W>BQN9TB;)3ca-qZi=54dz^)}P!Ka!2)9Tb(O$`5t%s#s4jHVcc<d(5=kw^5@*YI`!nvys;y6AiXC;RqQaA6U7Gz$`'
        b'TgQ*O(_a=%CIC~q;IWWKA68kO8w>rVN@7SzwHg~8c&(0-{Gv;QMX^#zTfmhDGxxO@b;0GwQSy#1Kc-H+W6E>UWe-L0<#b=CK'
        b'r$rwwBG#0Lct~5cXiR|cj0EzW*VCV8;@I(`NjBU!x)1eC$+h<6x0bRdySzkcblsj7p<g2J5DS@$*@1V3=5`~74<EFuAH2WPe'
        b'`Bt$TaZ7+(|BB`gkvu{Yf3*Md7LBEF5;pUNDC&huNIDgG5A@8VIIJlU=qeisO!<xOI&bT94kjOk#JiM5L%LMc|=zghSF{MNz'
        b'^01^-o7JaI<wkr6WepQmAMtg7c0QXs)Ep3h+LGiAO}66GtJE-!)qs?#`oUX<)6XY^2Dbz7-U22%pEVYeg-d-m|%o#?fr;arA'
        b'bgY`v=1w-14Vr0=r@Wx7i8uBXxcuerAz?+R^LJMJed_GF9{&sGX0H$7!lH8;RJeI$?UomKQVZAvUM4Q9>7NX}qzsDhft+7hW'
        b'(r07Vf_kS(F645x1?Oc+aq7bq7V>1;H8!wN&uLDY9myU0eoZuxKrS&Ju|>IkojrxBqiwG>DD-$VoIH;oH{fe>21!>;wI*<to'
        b'^nDA)8uBInnx16$@5Vaj7=~dJ?#m)!!j8F<<Ulprq~iKB^W&g1~+%aIbp|lkI0P^{|(Raa|tF-H+D`n!eI6cr!bO+69WfSmH'
        b'=(FdT}bo3dtUe79x*`@BGb$wzr}@(rowXLe^_z$&(^o(v%=SoU1Pnw%Mz@uj4ks56^yzqK`MT@hdff4S5}XY+m}~rwmQtW>Y'
        b'N7!pQ5PKc@?z-fn)M4_uUePd(U0G-zs#^J5w-+wS{>&}ag;ob<Wazj8ote4;L2%#B7z*jX?pg$m(gN<Su))ri_gp<`pIB99o'
        b'>JjlK1BZ3~Ey(3xV!{6GvGaa#`ZDFuG3;S(;YkJa9{R2}!WA4pl@8wgWt!>MBCA6tsDz$|R*;UU*XQRjO!e9>y^?WDy@7f2='
        b'TYtQc!EW7!&vFQEb|mn%B8pD={rG_iCI`rr5z6JB)BkWn2irdvg?4jMa<@Ze3>RKjycOAi{x44}6jG?*rW1IdaR0p5YPJ!!w'
        b'dHo5rT$q*Y@Jj1Tb{)JjM3r4Sdo8tL4i7I3coIVF&Q`~cGomx`UZ=VtrT|aPu?+C0!AFmW+jv5%t-7MBj~VgTOfd5{o+2REV'
        b'TPNM{X+@i@W&e*|Q*s!*Mf*>L<S}7f-DI@?+^>Fla9Ak3Ltcuf1h3y?o*6`4f#1HcXSj$s0zW$Vi|;^$@=RAHH<CJH3>`%4t'
        b'8>L{MNxWl&s9+G*Ou;)9G8wcbMiUF`|CEGM<F;NYQY$B7YC=n)P>({z{B1{1{maZ`0d?jLYg{Zj?j6-+=U;Ux|RPVm{i=^zI'
        b'JlU=X9gqPcE=TBVS?DuBs1e-V2&Bun=UFWQb3RFCl3z$#=o#cx^o*0r>Aw{0$oN!!*-1kG$G7VI22-S|}lDflJ3nkF*Nb(CJ'
        b'w1)aof(g?w;YN5;C+Vrhz-mFF*{5%>SDXjNk=ty`vHg|kC@o0V^27vl7B6j_YV3}74eg93$r)@>_XsjErQdpG#-RGE;E+udV'
        b'jxynz#`qT2|9)f;x{9Ih=TLFeZ9@(VJr5o<wJiT|C?pZzdqqQvgjPikbnCGIzN46sJohcw|3&pZbrgk{mtmNHFhN#<_1qzo4'
        b'Fy1voEvuIYL|e-GM_;>GU)7Ju!#`)DlF4YiGt*NrIsD1L>tOTGp|>4I6w_e(n(gr&_Ib6LQ~cPbTQLy{FDAP!O(v+|Lkn*39'
        b'e?LTSylo6`i)yHB(Q_^{nBTw94nNb4?1qU)5lX>JrmE{&YyjP)a_2~HH$=N#&70M$(fyJ_q`6*Le-z;NyNRcBp7!ErMV8#<S'
        b'bPg95NTP0fJfSGbcty?$kOZ>xzWY47O)z|?>0VI*V8#*fC%Yw0`oljiJ#j%k(ko{9ts|dPI86K3x9p7IhtY86;6iZD6C9NvY'
        b'InZeHBW-MzD705PJ&3_~n?zn@h~bVVv*-MPJ4!uQT%xh+?I*$gT#Q?P*q<$nJo%gElBv0@Nc*8U+7FnlKgS2&%XdmQW7^l?b'
        b'SXZpdcLVdMH>6!*QS_K&?R)%`vlhWw-HYTFT-;l%TRu7m)I9xOh~bIak~h{)$w&Sa<1>UAslHL?fXIWrrv78Qz3JEkGvngyH'
        b'Pub!$RSzFT$T0w9w=K_6@=BRECBmsxNM+o<^g6&^8h}an_tOUrU6*$;0%%FG_p3xH4p>zRIac_*V?Aq}wK6azfn&acU867`A'
        b'JJ?Jjk6n!V@HF+R|>SYjlCHuih@i7YAbe-QnG>O#s@x26BBvgF#!HWGi@Cq9A23spOXRA9>I>0W_oxo)|;7#Y=>LH^aJz+U<'
        b'B92Fcn)G|Acj1l_|Oi0c@;IlG&lV89>>%YA)_*rhG7z?-BimYEmPx$LZP8$|Ja%vg<fBEu1bth-6Ykx2CKYUrZ(4GB%_%i0m'
        b'|Le<2r=2?EWH8}}L%TaKd6z$S_Yk{2mh9)%Kr=@ZKV24@ZOHwy8nHm}`<h!6`q!*quSh24^B4BqfpI>igA@$Q{M>0nen65Uu'
        b'On*NR(yO;PXsrSx1yLgoMAhchVG6y<NbtfxofisRVU-Sd^Q%IEngSU#rFK1T(OA{YcwuV7}Lx1+KLZqAFirPfB>O3qwj=2f4'
        b'!mWmSNc(bF7@N#Y2{2<XPz&0?aL`lTQg!sCl7ei#rW2(?2czgwFY~a}UudJI(sIAqUOGB?44vNU|0kYKQz+-yX?h`<X}`nhQ'
        b'$O{>}Trh1=1;474`eW=NtpC&fLKLNg7+u3}N(X{ygSK>YkKUwGOkBkCj#F}^|94zguG?rRFNr_tk(U#aLs#A;f)oQ+De98@P'
        b'0(cCGZ7LS?X`cE3!7&+&!B-P3~X&NF<XiArfQ7|}nP~jvDB}{+27rBZzFHPo0<r|`HItZyn9U^3glb-HTDhRHn+alJYf^z{0'
        b'z}T^^=hh<%JBkAwt0=aW*^G@{Kw;1`w^v$w*+I`VlQJYGJ{IabsY8?fE{XMp6JJX&v$Y{#3%^zKATi5qE$frx|5A)ee(p<_8'
        b'~kszq6fFyv?NY+wQhqs@Xs_>e}gto2jlq|FjO<H--^Kp&$z7Hj_6ccf0m1uLDYhu47)wgerd#9nq97BX>e4C2Hox}4+a0;;<'
        b'sGIXwh9@SF8N=5&rmj(WeZtc*)$<d`a?@_nC#EsC&|Kl@}ZP8+o^iaM&69a(Z1CvDuSPZ}Ry}@|Jsc{_cJU_Q`!gf1N677{B'
        b'4CaIoA{cMik08r$QrPK{x^?}3VCnk1DS>WT_e$DeK?-p5FkHnrQ8av1Z2i!GnXVux7Lp(MhNvG=yFIqV=NJ3UU3VrQSw*wq$'
        b'J;)&|ieg!W~_ek1XVuFnSpw{}y?EBNY9oDA<=C1Db1qs|zzq0GTE!s)ygd{SU!gnL?pgr5;keT@4AqpGiD5Xk4h`sY8%NiNw'
        b'mBM=|?98#YDf$kn<;Qk(v#q3~UN-R2>~I-x>2Y%k+hOM7Y#|h0mHhLyB`U`;ev*C|=zo6qusddaKBQ^GAqeTf=Hu9Y&TE($('
        b'7bQm+KUiIMIHIWG1d9U%q#){X<_Xa4;BWhQ}ZKbv76RP3uBSyt_^&pL9y$X)NNeC`xgW>!n-CQ(D;r+qu!70s-4r=QMbO?tS'
        b'n?rK;U<8$OHsJv)@zy7Gu)DrQto?|GU=8Y++uW#smZ>F8*I?$zJ2HtN;HLWB8|yI?GrD6`^Av^3bb#``qLS)zo<{_W%R$-Ad'
        b'X+W7+So_oF%NKgXY0U-?7fZ=K$d5@GEA5L@Oj2b<DG1?5>7RkWk{2~BXsEav?qj|tz!_qhw<fb!LqK8{#+(`chK%~sx3z2cZ'
        b'Mg}USRR`Zq6?xAGoqKOiZNd^H#)6C2hOr@aD^Ir5CwC|~o*uNQXJ%44RpoHO<6NPtE?CvE^t#2%8jEnww(ZB}_?Fy?maWHZ?'
        b'cG@!`R7!{_?PjB@(P>Z8k`Cb?0gr_UOq}$trc)SqElWoC7xtgtx@HE89WNm+6=Y5$zXhMcIr2I&lZ=F{Fw1ksGJ73%U5TE}8'
        b'9OrW9g6n#T7-!SC$6leaBS}LV@-<xKC)j}Lj2HF_ORfIw!=;=^xWV>r4ZaDoo%ubB+slkbGw1UFw5cN8$<|JyfW^HFzmS5QM'
        b'I#22x3<r%2nVZ_i5qxixkT17q56C&yG!&bia0yh3#e8tRg}3<s{ol)-bNY)u_aub=%Lg_%P&G_4&=hIC4|_XbqvDv|g9(T^5'
        b'-vRrO>wQTP1^_Gl1>%-PSDGr|zxg)0hN(88<ArH_L>s*|<{0%invdp$S6ck=|lsEOiOroux{2{s+2sUdTKu;S+L5#QNpC$ef'
        b'xoWV=_Dt-+#cD#~%rjE#`kx*2`Wt#=qZGAwLEdM)y;$maScRH;j#7=pr{HEwBLEf0k>$OQNbfQg;Tu#F2ua7u?vB!9s9oZ*2'
        b'cqL`^`t&o95GpHAVOxe>Sa=92c+Y#<iNY+aQkmmMxaB52b*?LhZLSO0M#H<v9e=)HYtOruB^Pn=oyUTkMKC8Txc9s(`Q06DW'
        b'B~bhRWWhF9{D_)ow=v_=-M?D7X1#^EBUY0$qOjhb6gFq#4lGxp_Aiyv#k||^mcz5MS?n?pM6IejJ?_V<cKWce3A2_g>3tSf%'
        b'ghmve?b$9NT%SY@&a{KPWp6x^BG(?lx>5d;4GUN)+~c@4NTZ3Uxh;t+$I{o1*aku1Z7$*VHIPH>c3j*`nCe<onf(gW;mrCM}'
        b'tQi!+bhkB}prb9*>hike_%SiC8X>JMB_xAL+>tX4=}G@RhAbknQ@6U+>L-OKrpBv_f9yArYWe-sm1-<^LNv#uYOlz02zYG2~'
        b'mT_*T{)Rrk8^Ow__kc9J84*p-oQ1|%(fAc?X^cSOzFOZdvDvIl$_m3Z~Qz>|FM5Ae6-hvYbY$5jruJtbf+q)Z!DVl9C^Gs>*'
        b'&Iu98F<qaJ+g6qCe+#HJXZ(_rELyvz8wHx<J_%o1ToYe1B?hM^v4{HR#V6BbRw-SdxH1~6rsmBscSXTurJw=_^z97Q_%aDr&'
        b'$W(Uh`$DpN{vdf6Ps@o?69Lr<alzT6bo9?H@xv9#0$R@Q$b<&V!g_*6uVKCe>~(n#jcQ5TsuM{OIXPI*h#|dfXcR;2TlPFox'
        b'it2VKTchX6va|6EYjtq&8X%;f9N|st>5*ikC;!s}JB3`J!c4C^Rmz3w>dP?w>dxW^s^H_p3crfFStHq~(niJ6^WsQdb!@;Yb'
        b'HRw^Hn}+R?|pp)9nQxAPN2jI|eDNW@Zb@^|q8x&Ocy56I5%%VA-_+Rc~rV@PyqpD@rS{RQiiq)>Ow?53+zv9U2_!$As9J6zq'
        b'gY01BpsC8oKEQykR8#DK^9^j~`*yD4`$kQ2)zeJFyNG?NL6dH9`j~>RVCsTikxMKO1hl+y?d&9c8^%a6N?)FalAh`(DMM}G_'
        b'S+a|7CmD6>vL^Vlm}M`3IX^ezWnT8S>pc%oq|y-o{nJBtbTY3KU&q22zm9F)_JqF^UJp(u_!V=pEA(T{LuqWDaUoPrAC<Ou4'
        b'Cg7LwC=F&fz@czJKPeeNUjh6a*AP-S-<kCA%)7){DZM<^tn6DWvV$c5hCmDv{2mHT<OR##_D~aE=RGQIm4Gu$xJ9kc+EF?NO'
        b'&C+7K+MUYp*TQ#8<^-2gL<Zv~V5EtDYTxc+GJMKI%WKs(VV}`!ivREzA=CVWUJrt$UYDJVyG+2nYLP7o{*W9>D&u7Y`d1f8r'
        b';D0r@%gu0Y7|weCm%KX{!0{P-V9LLup*#A7xTIzKL0v6;p0cSxL}M%?d}&pCgVG`sPIwQsLI^Dks0v&266Q<%sd>9--?eu!P'
        b'vuKJ&4-5fq5-@+ox8t~+KB;m!!MSW{kCz4`hl*s?ftqH9slHzsIH~+(}Q$t(1{&W79TDIrX+|LQ8sQ;~4ccz=RDxiJ%vnA0h'
        b'F;Rz^F3XDzHkvn&`ToOejhV};Ke%D7!;AONYC!$;GGTRi*Jt^%7hR{6i+GBl3q)>dHO0g$C9VOgY)OrdCH41cOde)km|HrL7'
        b'E`pyg!Zmwy8l#~t#o?DU&g-W;!<Dse|(<(ZtS4YHsa#-v;Qbt&%{?eop_z|Z!Mf#_~pO@T<kac)<StAXcn5@p)gbCk!+7J)<'
        b'{IQ?L!o-yy`et6fYKbP7RPl$GWO#9W&74W7dT4mpv%Z&r-rxHOs2Q5hxycefb;%Ts&t{1D^y&J-W4GCqG-<cs73_VYSPq{Tr'
        b'_;W0A5_1mQn1q={6VnRHmz(w`kOjpwxbWn$@S7X%yZ*ga34Em=a8Wo(0P!X*}=`rlv<5&s$<tAUwE)Q01xOeD=Q9u)@TL96r'
        b'UI<z>=a(KXx;v&4BQT!8$ajRMt3p=NKog9@Vgb#RCt%PP9<8?Xqm>4+DZDwKiPym0E5x(Squ<|jR&7U0TuF=C`hy6Tl5wFIe'
        b'!br-ijh5I{qL}L@0Ld-J+F203{*5P%g4fxfj{?|2EiW5+-r(Ij7C4o2!}+1*R>wUyM5%q<A_##h-L-OHXBt+)4@Hv<%A+Cg<'
        b'kfeIz;jgn3X2J7ob&<=ZOd~QsPDWZDhE4mPnFpL<%Y4+3?#~X9^it-tI=S75S&(<u^Pe*cKP%`tj(%MJrMtD;>!n_aZx)Fn&'
        b'vy76owsd<Ps>xk~94P^v#p<^Ma5Vv1$B}ZNmC74ctzb$Fm@diA|A(%6y)$6vW@rJJkqoFU&8l1<ldsvjQM}J~=rQDjr5z(@^'
        b'omw%i_y1RYTk4WzB^uA`uT%<W4c3^HmWO~_@%sT5L>Us3yB8<g%Ogs4FcvxHX`oMtRkqQUaqta1j5R0q!T!S1$io)jpo;PIf'
        b'rxny&S9B{Np&I*I1#RBVIbUN`PyA_!5&k5Er_9V<(0J7xfkm06pzR?V#C0hG+_Z^4o5pAE3;9MRT%m!iAEJGG*E_k(=OF>8A'
        b'x^6XaG6{@63CT}1&XD7=;JeFUhf?HKHdM~_`AtELzlr$^uvnKNEd>4_GoAxDMeT{01Yy4#>?ZylEhHF0dalV6UdYk5pG#r4)'
        b'mS^3?jv8kSmOmx_di}E4~a@!w+e&nhl3$q&^T;)q5;~%$4k|)u<y&pxfGN1$vhfbSGjpef%Bifb6SwJK6<k#RIiMGKr_NO4O'
        b'YTfRKjW@FwiyD)PU4L*;{<zI{QeO2n^)Knf%6a_V(^46jOL9n1ODqSzBVz#^}t7YZR!bN_zHzKhIA+5!7v(*%8Qs1jikz5l~'
        b';!lPL)s==)P%gI)Fd3-aLqyKAdBE>_{885+9A)$A9+6)y{<!9w!&dTD4E*!*4^f^xPLn?WRBzR+A~Hf-k$1cS$=y&~YXX6%V'
        b'C&|CH{Ukv?4k!mj>Qr6CU6ATQk8s>*U_LmU_7*4O7$%fI(KCx=h<2@`Z3_dObeE{1gWwdfZGr~=MCAcn2Hm2d}Ir-(TNcaA+'
        b'3Z<ZkRd8|=lPdb)1tdgse}yv2f-A$o<mFrkK5$C@d`At!L0w1<j9<o?=V1PF)mtMJ2tM0$R1i`_KhL2tFKT&47r{eB;39Dr)'
        b'U&P#D1myuS_*<->VT~r#7WD%V4$gP3i)MYHez)e;Nx)6feqV~9M9UqhV+r8hhS{=k7~e<sIx^R?d+~UxcVuDN{3#l7E_>kF_'
        b'Pfee%Ix#n$WfJ?s_%I^WCy97xL~{n5Y8XZpIdYl<Ku7`M@*nq_qqrZtmR63;gtxBw>*Lwqc4K1jfCRyAG*kuI|R@X76b>$by'
        b'D+b+r+2o&Mm1Fa{3Et0mANt$*i`HRQb-4`<;2<LS!-p^Do7-8=VrW{k1#`!3nCCCL_wlqE`12_Z?6B$Xr~Ns=T<Qc02!5|WU'
        b'll8_`x+9b(Vp@n|8_xHZvf99CGo_o&c`7Fa6vmWBxDCl-5+qw{9CeM+4FnFa!E(9!(iOrDIyY8=&(9?6=Ul^MA{rJcWO<C>t'
        b'2&jnAZy$tS^+i_zy5BD26^6va=X15;;@>b1H&ys~*Ah_IxV#J@NIcE|Am}GJNh?FmK8>S(kfP2hCt*eCg^zO3RM^{g0JKt<q'
        b'#{ITe!KA;8ik{yx<Ml|UUvxApRryHU~j{zHl}(F_g6yKhco=5pmtzIsR)d?25vKhJnfZR84wU;X#WigUpCWB6k4pZG7ogGOz'
        b'0BOEt{W0&r)UgFdOoI{cSdeM|s7k2x>@uK^<xwv=w(Fu;p?g3Xq_6((AP=g!&5$3&2IMu^t9x_jN!JjAGhCdBD)NphFu14lw'
        b'R_L%L}8F-x#pX>_X#D%<#6;-FQae#dfZeYMdOnB_OX)zDwbNEf7f_nw}Huzm+yfP|4xmA(*f-4Le=$&#B}*26&Mf**X4aP!D'
        b'JDd@?veb5af4jnTjc&vZVqYsn1KiYX<shuH<!T`HsE@=j=x)&#x14BC>3$Q@9^2{d&<mrABvxGcW);4hnIv!;$3uA5l#{l|6'
        b'{=9I41aBD@8=MzZ25CX&>V%)Fz;{q`lmV>q%S#v#%ikd&3$4e`h#&-fo!Y<)R(jQswSnEftYQJgzZ^U&49*9hE!L&JTjpGV4'
        b'|dA;m0;p4XPY!sN3=X$26m45&qQI2y#7lTCZ`{V+Crjs`_**FTKeKE6Q;)nrx~!<f6mKsz#Xm|5xSS0SDZsVQVWoR?`I{e*-'
        b')@S`_(EKC|jXNBie1#^A3o5T4jF=x`&=9@xbKbLQOR=c~bYt3Yul*S)!1&eY{u)`ZqAYh{Cjyo{K7wno=~muz!@q$w5!#{&Y'
        b'z&zlLu)AmFWAA`M|fHA~DuqPZfNgx)v8n|YyM!KjrDBLhX501`h#H*5l}<swU}X<d@Oqy&{K90HgS+_NQm4G3*tDkKhd%Hf+'
        b'up!Seom^6G~X-i2%v}LiCEtKj!aOH*Yk88!u;GOuei2<kuzLeYoB@1`VlYp#lwK^SiU%AeC4P9ntC-Pa4@L21FJQ%M|lY9vs'
        b'ZVjQfC>L~!{6T=yx2GBU(A^o=7z)`-d2Y@H|GCcfyqI@MLhA$p3YqDnu9WYAzy8#!r;DBdYlm^_8!*ijHe!HPPJ#SZ2zb%RQ'
        b'3QR*%`N%J8DLZb3yj%w_4y!0Tm6|JS_;wRO-DzrQ`_4};QR?I7zTUJp%8?U@5<8eA?yCz4|~9OXMdVDWOAen0oEUu8r6Zs$k'
        b'CG`kg!<j41)c~tY;L&i|x|?3|Su&Y8IjYkv88`4Co6Q$l$?}e%anD2+dW}G##&BOqAI`rlHecUYO+j@tc6Go+Q&w@aNt#oeb'
        b'{sD~?LhlH{171_H4XQzvNPaB1>E{_u~Z6xi)Co>&5*n{7Y_x<2N7qM%vjqc4R~4^0nUAYkZL;usUMU(O-VL(8jlRX(swd)@e'
        b'yik3F%gMrP2v<nQXz1g%DBzl66DL}xfm+sLpU@ARG;mF~<`c?v@4lJ}&fZU4aI0VxdKZ_7z^dItyL1WpmQxq7-{B5BJFI^yI'
        b'C1|bmnI{ceQIA~+NSe>p!wYsIXJW)4X`21O5!A<YqnA*9JMVdc(TAgI3^29)>qdb2z1Jn$5WA(ZQ4sQ{SMR$CTBEu<InX$)Y'
        b'QjyUde)kk^7K}BrJ{GvUIYKs84Fox;=1O_2bCe5HzL&ZE8aqA8e3r|29@Uo7H)vhS;x<=fQ#E3I52x}Et>&RGL|*+7=;`WBY'
        b'I>LH?*^$=NaDw3*^k5>`AEnrFDZB-Vw<Q<MCJT={9EyDg&=nGeIan>M{wsCBwcf5GrYNSp#zQ7Jf${F>^@bIo15Pe;?Q@&Ar'
        b'P9$y`Nx(O7Zwar;*Sf?c*)%7Xf~{xo%{-T&e1Txv+o`T}J4yCvzspGC_i2`bx1_$QWV^8GWOQUa2f5sISvd4*ATW7w0EBv9u'
        b'!yUhd3dqgh*>1m8&fYy?!qXfjnZ8ji5rCn<uKN!oz-dqFI%)Z_95I*z?;>E6`E1wYrL|+*`;0mpqYuZX6?eyMg3R1PE94$d*'
        b'YFD2W)p@jk3<d)vBf`O5Xu;8+ko0$ljv9pTl;T%`I;FnT1V{)s#Pb4Mbi)P)*oFJ9u!H{RS0DL<ika@m`B2eNv*i{fJ=$W$4'
        b'}3wpC>jBYrve#ZlskV(7(8-iJFSMW`qOceP@0@nfsnBa%~k=&g;7Yt>|4{T_hC?BF^3O|x~_5C!DM`yxgzwzGMi4wJ*OHe0t'
        b'yCyH6%db<&LU2@SNlJ`6hfgP`Z~kUHu+3MGdqa{LO}h4*tuZ!E}$}10Gs(YvP#DHYw5$kY3<0ECA~peslFg-RmBiYKZ#tX%7'
        b'j1h97oNfY(-t`GOK_)eZpXCwA|R!TDiJJOQSUxyu(*THhZK@TjzR(gM5^H~nHjgx{~rYoIW@CY%WkPggBNDrD#15tu%6WkwR'
        b'al|s6_2`Xt^u^a^4IJqQ5#$Lb85AL(^o+KpC=-KgsXY~`FjnMo15k+F5D1Y^J2BjlVxB^mljGW=ak?*I2b`n$_)8-&#btPta'
        b'f~j`KlmV=NY*)4gRQ!r_q@bnZgcSv2y+UR*JkJ!o;DvPmiUkUou<lPGeaqmYra3N<qNOTJK;>jEDF=K1G}67*X&974h-_0hK'
        b'tXw^!&@n+xE17}2mz}_8zjIe)~t|%XrEew1x7)qr)chu#Bb768&$)An4Lkbr@+!9!;(ae?_=rQ1O$HT@Dc}`&CWXoq3a>LOc'
        b'q*{Ro8Mu)SKvtP0+EY<19&yeb0Xnf%n>8abwe=du=pB2PYrprqKTSi~BtUg!`BtkY{j7Ie^gZXFKOXkI9u#3QTyur^`ZDZ?6'
        b'V|oo7cr0}^I6<i()nb%U%lgr0~GErPJf9WI|>`m|QJ420LdUr0-mS+|5atddUx0#+=_{T&Uf^dhTB7~`EiMS$C*W<vom_h%+'
        b'CA%#!xyAkNTTC-Dziodb{Gq_LOy0IMEWZxD>fT=9kH3Gt3X4Wl&63Nt8ENotH7O73Z^cT)@arh8)O_2xsvf6|Bp}(y-QvgC&'
        b'eyNs)X&#$egx>Sk=0Tutaah&>dW`Ok4@28x9}OdTbTInZ44C#UUa<fw{l0Fv2QD}3B4}5=;Ie}?4B7J}SVEC@u>v<OT8DUcg'
        b'XL{K8lByztd+ze;iqMW0+{BFT{4Ht3BI2M>bFf<?x4fN#Ktd?lsc_uFnRUpHAzb75y^nb>X0SU@N18Ray6v%dD<(2+wPgyNz'
        b'fMcK)@25@06!$K;6@j5(^lypL=8;D9p1C76WIA2d`8qE7hlSpuZ_cO$2nXFPQ-o_Y+spqxOE;K26Y_ymW?U%=yPkS7GOiS1V'
        b'-*XjSEjS%A9brgg9A@xehgYlx7NaHDAb{2Wau3X!m@`ykh|m_euLI=4oI4{HOH1;FP;bC)Yn>$DHZL4H6)uNl;RXRc)c$3n4'
        b'{O*LvgG6Cw$4fZcc_gi3LMVThoucmC8y)~hx^@SY?Ue)o-0ZJx5|F*#1c-zKxv=F~r9UuY{;;bMa$dMQ{2Mk&w7;%_{p5v#S'
        b'=&U<^R3i*$7kBR;r6c7NS^oVrGd>IkI!W9~r8DTsPj?wml%rcO2hlvfDKa4SB|cXkvZOoV9<Z0}k&}e@gl5AT><wLHmO~5Q='
        b'$;V*BCFQv?f{KPKjZ1-|Dd^90wxOv4>G}=FPCje*+iY5r9w9R@`JXtv$UFd-Rh6!0DJJ%Ndjc#1Qr@Ve_xX_3356&0%^CEyS'
        b'dmBgiLDw2tndS%r}9C_|Y=DTKIomAs|O%^D2rarIZK!P(+@PR=|>vC*0`SNH%%K6oBjrmsRFeRxGWb0bhP>rzqXCyQD$IUV4'
        b')@%-Sye!iMOdD}VfeKwhx`29S#K?egGQ5Uj@!>IUw=Hi6ZJyU$6u*sOM334BcZU$p{P{kJh5(CKZE5P|YblSdRGUb)i$C?x-'
        b'ExlV$QWYk9h!?e@F0WiCAMUM)l<I%|nt=m$O57=!Uk3~T}eOUDZa0-)#dBOeqz>FX`4{lmv0n?JVJT-ulKbz}8VaZlqkQoi('
        b'l?BT|(;LAcr!TgN8~9YJzOq0-)AAJqB(zi4#zTR@y<=fe6QcD5q2C}OTL83v{yD}6>!r;2SkSr9eLa)<{&Hm`HQ>EJ1iG5WF'
        b'6+U-)pec(cot6dP*CUP+RIP5FWB}R20t_ZkQkg*9iPJhU7y6F7zlECF-B22?@w={rZ)&j0a>0-i)E;7uDT$2I>&JfK|_V8F9'
        b'ofOmRk!$MrffB0?XQ3Ly*d1%SwW8vT~dd1kbsuDnmsCv=u<b+Q3m>%D81=4-}1^i$y5>lXj1Sk@~-Zk`Ogk7RZ5=8G{pQkg-'
        b'v}hynI%#hh5+BHOZC00bhQ9S(ttvz%E`7-^8!6{X@IwETvctiE!7h}ECG;YX|f4rLjbeX&$i{=cs^4|5X=K_u(JDK@yjKIg>'
        b'?-2$oK2`Cr{2n)f=yN8D-3Gm_EGG##4Q06;f$UAWSf*@qw&i=rS)R2_yzuye4wBtPpD~uQU0GMw`KgtJ|f%a;SFfw#%bS}`8'
        b'f8Z>{nDnk=f%A_+2XU}ecB#_`XH`v_m5skHdclC%;e=E=Fn9To6zF`u#-#xnk9;=J8Q*j0tT?zQmd}d(SDl-LK1zjwn7`}<4'
        b'|EQ6*%4rMX68OO=yXz>NC?213$#;osfZDRzW4y22FN}C_ZI;Ise(~TK$VPeQP4M;NFVRa`BhL3<<C8hn3xf;d_0UUWZn797t'
        b'nQT(>{Pw39i+0&=I&{$^<Ht-tLTskO77com0MTQ<DTv<&Rt@Xq7k83aMeI6WItwK5xDNC_MhUhc+2^VJ$+|<@hb{fCN5!1FB'
        b'!U<u8={f%|Nb;H~GZgZ!gf<Caiy{<Z=iWLys#;D(5R79C+IdOz<V3o?c^`DpibbBd1THTw(mD5~J|rc%fmWLvpHx3k@6I$)1'
        b'~6;K9=5H&wN@R%C<s0dcUdREp@^yhr3I7%%KHjt*%w#GynHz=&!Y;6Hq?#(p4ONgBx-$=jSsd7U5zQ2BZ3G5K!2-A*i?54zZ'
        b'O<;%Br2-_oGVR;JgUett00#Lbt@i;}!Gwq^^!LU&5|CZ+Ftr+c$BVOv2(Z7?-oStwCvP64@i!#L#HQx9gP9bl-Lm%OM}gS>d'
        b'q3Fd&;607pSIT<je<_$Bj-*BWdc8Jofk7jVZpPr_e%(DN^|q;{`c|L(fc2<Kr+e3jKBt?Sugda=sZ3ilg^;VZk(_Jh5PEob3'
        b'kE6SWFCt9hSf7Ky1=<btQ2kojn>(VDG42rW^r9OWj7QFz?-Q292jwd%*|#nDXQH*@XnkT<o0@Tn$aGk{u6F<hYHy79XhjrSW'
        b'FtutS+aBMJJx&kYe~(~N%T)33c*bSSM4`YVK5*PRQiMWN&UyIEEEWAtFPGCFT@zk80rJf#(XCD>RS9j@x;jMUrbn=1i5&)<-'
        b'<mB9Yz9}9Leuxa-qo67=V*tYNdEo`;4`?QuswKlOYIs|V1nLGZ20<WChH3Uu!cX|{Nm~wFYVGnt%Y`RuwEs7Bpu8Sl|WCd9N'
        b'`=e%7K;gf?y2@cgfIo%0k{iw(AVED~=z|G%OLrD&l29TaHself?Cx_BA|RKuewh)h&mP+&fZe*&sec3jn?_fKpwz{;9!-GX-'
        b'Mn%?3u0%k#r{7mBrgS}c@d~^<;lXHEEHIB<)9d1%p(V5MF|KoC%<K2$pE(woie|x-#NBG2-Qv{JZPst$#NBO0NkT)l`ya*kL'
        b'l9OL4k4mjaejy2n8n@k>K_-v1S?OKk^(o#{!)#zSgD~du=DK1?=-*&F!m<yAS@J;?ls0FZ-wb=A!w|p{XQp?7N(`XEy`!MSt'
        b'UB0+()YJg!HgK%-;iFA_69Z*eRp!0x5zO96B*UL1Ibz@&({O&`_ih_cF_4_Ssno%{LGag5n5PGZxy2ftn@pl<IRr(6y;sW)m'
        b'Ba^v^QH{Pa;V=&LnL^%qx<`gBbB(UpRtV9~ZSc=pkPfVtsU6B-mf-li~Sjeva(XK^db;XUoQ4;mLJ$!fx2vBghR>jb&Nm7cy'
        b'vE4)EquO9|@<yK?HaGmvkS9=Qb873D96EP--e_UrpTpOx=ph~KU8*TeV)k_9B_#@KeqM?_3|Vd``ub7oj^E#YdPJ?BL~nq8#'
        b'gZa@`0&kQfgnBa{RSD5m_NRy-j{%gini4(%&xm@)W^cT{@1pc61X?u&+DvzHb@|5Erz_@Hxb9g*jK0Y=B>drg^lvlbe3450o'
        b'>SfCDhH92dMGGJ|9r)T77FcLdgD#uj454bz8s^Zs-?Vyu%WcH8`d!1lomk3BP8bi|Y5nK@wBq!xN(D+Eo&W>;cHuI48w{x@$'
        b'grl(EF$WlDt)dn{r+f*9EUGDDe3KyShqVQUO*T6E(+iS9qz_N*p=wJvmt4d!O;`q#gbfrWbsfF=*uG-33V^tVuCLy0x<wF;y'
        b'LS85DG$0@VON=%Y+2({tGk%B$d7q}rZpd;1-&0hq5_6CT=-<x!>@W^D6F#&atI~I?ERCkB=1;EGUO(dG1O?Mn*!&u(QJQoN#'
        b'=h91}huwaEdj9$ngr>|%h%jv0u0X#!X?#ILVQteJ1h{WFTx*MkJ0~yOl9*?3N@z?P`Rp5G`AJCNssFqjg|2>8HlgcY+`C~h1'
        b'6pS+?XN-W{<&wg0gFx4Qn12c{>R%KOg|ty5y%I|=hlr0qsq~QPZw!oii-Yr1jDQJHu!L3kj0}5*@y-Aa(~^n!;5kjBja=N7v'
        b'n;P3x$mhF~{f8Po#fp<_9Q5gV7NPFwp2)jHYYHcE;0_{dIdj<p}w~BHFR|%lTm49J)|yrIYy$Fh1;^fus=P!?~Kt;+U2A`-m'
        b'e2rb@4mc%%F0hI*1f75%w_8cb+fwuG-3jem(6NK<Gf9{W>*F5mv>g|fWpCSw;GBZ!rL_$`XUN3V`J^Anf@xwpL;C?xf}tQW8'
        b'Xx5<eRFh(p8vc*S-HJpG%U+1bv#Vl-lUv5$X7<eInv78t@+Bc*!f!KcZ4E;a}LaNpo5H_mPL|1_&C;K6ZVcX}mKUYSv1(_zw'
        b'1ay^`ZeN5=QYWpYNvzvFBPl{bP)BUxZU{R&Hlc+d<jgvnIGC~7azspuZt7lGs?ps2o8yldE<APFjDa;D6wcX_kSc3_?j}siE'
        b'myyT(`(KIb|Z!rt(N8>MqWO%ZYO~PqRD<fy!gxK*~&x~RQQC|OJnuxa9a-nObcB5{FE4G3(M~|A%Ns^D>6b;_jS*g5}=YlJ<'
        b'I`8b??Pu2>SeOb{U+pw#<EqR+j0FhD_Azx7V-%Y|Gj2Tr7yOgV_iEeF>DXd;Nn4BxYQM#=$;n<xCYSJaAS0NMO1;TlY5u8m{'
        b'rYHbt@5%*-W%m~=1i=qC~tC5VD%7D%0}agxB{xkGZ##nA1iqG~FEX-}@X+@teQf2E}!t~fGy?GOR!0}|hMVN??vBMJ03I%sO'
        b'o#EO>%>{1ft)(vRINT5$#Ss5K?_#~TSg^}HQR9Bm(ATKI)n=F<pMud(spn62G=mfSbw>Z5YFuvwta|t3>UCPmU44l<?yKDsm'
        b'3aw9gp9g{c#wI4XVtq>fT>@=(JdCA9t7hoJTNe^L!vwfDFt8_d=KLc9Ossra%i#M)1wj!|x%BMNZdBqv#ru?j=}yWMbQRkDz'
        b'PwOZ09kr&AKn1Ev|P#5MH~<)`|UwOkc8*e3s4f*7I6Z7&uFN65ZHg`ncRK~^4E2BD`QIjQv+jq7I(b3R!BSU1>&@8jZZ%JYz'
        b'2fA`0n+?WS$19g2MDiZacS|Lq)`zb%U6%a9#Bfg#sGo!~HzapL<Bn2ipz>FZ{s({}%rCS{itM?h>NtKCQU#E(_X*cNc91_vn'
        b'h9DcJDy&#J2kDI+JBwj$M^T>YAbZi`>MyNGnroUw0`z>d(<CR+)Rh)^~5!062K+dT->+PO;t(Q>}Lpgux{$+dP(RC?)<CPZM'
        b'1+A)W<eCXDo7<EG&{R6{=Rtuq<rQqFe9?UD6p0}02Sb2?G9`kVN<uV&RZtRaN8`vz4<~O77@k^l_b;H7dmg-)&H);fSA9q?n'
        b'1Dm?h$xjEq3hTcHycjK|{H}(9DVfyDR0_#?6On(Ibj>}Py?z06$bklNKmnW0ERw>OFjsgkjL!ZKG-$N9xs^q>!YIR0$rdYR='
        b'a-t3^jXiJE6PAuNe)XMJr}tt6$_wH7wmEs!_DJ|M;vJX<r<M%!Gl>xcUAnLS@R%Yb*396rXAnH#1#ScJ4z{t6{}s|i7geI+P'
        b'whH9jaSs!F>1f(nBc%l1AYU!mlgAAM!Crs`Di64vmvnsPU5E64I5&z`apv5!|9E*12(dfJWjscl%Mm7T&nMo91H4O7h+v0UT'
        b'34*X~L{%P}AO8tk9jXXHf!wfxo>R}9&(G3+>j*)VW#mIbS}$?*Kbq@tsdH&da(*X#^G4yvfSR_8+QgICY(;oZxNdbBw@xYJ^'
        b'_I7EaG9aYDqPh)%H2z2R_zh**0T1rRlPHf~7k4&X8Q<OjVBg#bXJMBz>Y0f&;8O%NSXGEQLav_~5JuDz)C0(^~+R{qEnSta('
        b'qM(Yvklnds8wlVUPjU1_&TN{ZkpfaSoqgU+l#>ovq%B2jseS?g+8Ex`GUY)J$*p_06Ih~o_Q^&atc>fbS_UX2zCo&r!iZ79d'
        b'*ZZ63+p}dXMy>JG_GjK*Zur(9=?m~ci2H;?*85Cv@h<iCH+Q8DBrQkTM?C#e~46(kQF@ZqlL~>LKZP3_Vy|`6)@0}ZQ}01!i'
        b'0{eXJ!#g_r6OLAHiV%moIbaWUbpH$PHP!)3IqNv+A8}E@IvJQ9maF-51=mRwYokTC42~1E$yW>@dN;m(h~60W6RIyKgxGUh='
        b'CY=cAi>kx4ng>?vK7TH2<)2_fP8tBLc{=-JKp>M9*t*-E3g(6i{;_D(j=N*wOmL(}cCwDplFU@v{+1BohYY)=_d=w7Dt;u#6'
        b'ai>4U_Jh~@$&K&yg-tt|H`d8xi7D%AUp_7Cni9&zgzbT%F#)Zji7a?uar9KTYU?M#=*$$108LDpylyJNGY8w-ElJ&MXF);a8'
        b'*-o|)*1j!^o|%hA^Yi2C#lcv%C9NBal%(|qh49g{`3;K+a63O|fC633<P(>nCULugD4O?CX(#E9h1PD7G{6KLkW^x0lke^bT'
        b'?Xp#w|mWFLq!)9JOxAkniF>+w!iM`8n6lIU&jL}q4~6i;9|Wl6$popau!PIYwlPofnJK&Jd{bS$jI6FOdeMFyv*@LmqqM3v='
        b'50Yc6NRNY4h?fAgU>~%75I585Ta&O$L@X+@T_AoscM<R0l{C5*Jd1p|LY`m+YREIE?{{fx~ZFLG<}#64uZ}qqSadK7rvDue+'
        b'j1WGnkFv!(?;ZZeo7hLatqm9j~Y%33{F5J%>PM*L<&hOP6Z2u!iG-msO#q5{i{n<!`#@W09eR&VW*HMHitkM6~~WGAV$G&4J'
        b';&ZQ3<I+4-DW`SwF%O4Xg^s+oM2Qk9f^n9B>_Rkl~^``?#96Rzpfd!186-^{m7~PlMh}o@uREY>iRK?viBT?hqRo=~lkTIj('
        b'bc!~Y8*AN3XjIMryA33^bq$jsacl{P17p9hY89gIKFQ!nCYl>6Jc**k&_lN8jyA~j&u6eOtFouFk{bf>*pENRaop$PM;i{yK'
        b'x0uXi1jczLE%{5@orV1n|V$P*wCW&x(zU@F6>Y@K>FXawmjG{bpOhX0@@o(?n46YbEE47DU1<`___hXZuOeI>u`codH4tqtX'
        b'j48#6A$%az1GtMr#qvP6?nIv$!cl5W6max;ZHg*{^O)w!@@Bt3EdlBxIkr6u~IT!|mzw(D&$>^G`_}F3Zh*%8eO^ck?i57(~'
        b'|T>2m{0B?#)F`Qn+Rzf6pNUiMpwg(78Z_}WPv8C}P6pi>Z;0(G?4fAf-ddOG9k+`4p347~oAL*nfA3Ar%3*ArLwu>k)(%qqz'
        b'ifRxCxKqlm^o68di-R~k6F2blz>ICh|gTi&LEP<#_ACEhjnh>LULmnEZ?s(F^QE6862gX;j_tleNRmgm}8QZ$=P4X~+WqvM1'
        b'2~sAaRdi83udbDcffc1oU+y9xB-oGd42*ERx37b`g7f!xLrJKSxfqt_ytdxRfSl$MiLH?PzU)~x*1o!u7sJ57uL}E-fkhKK@'
        b'{Rncn`#ii$3fpVhgHtBzI5qZMbb#gerzKJ!I$o@a6`ApU&^j9kUC<UpGINVv)vo?EkNbA_qSviI9dM35EGw!-I%5m!EgPAJ;'
        b'KoRj!Ww{THblJ@--bTzi$xcVqj&jn_wmjoR51RlEIE4*}G#bTzd0}t~MLW=cgUDh3Tn85hv)3uX(!~lXEs2(6tgV6G@pFK-$'
        b'+P7Z>a@KdS0aKz`{xlW^!)Q+Bh$me0H96mr8L%gW0MlhvD^td;~Z&5*dQ*!ZRFeu5OnI87!Uq$B@^n<m2~ww4rJxl7`}xf{+'
        b'~2o#H1MLnb64KA14A&m*YK1kjrAa`qzsSuT5pu7rKd9YRY6Y!nb)}n<yL5fE;NNnMGi9EcRw0lPLg(Nl_=)bQeQ6VySatKi2'
        b'!#d_A2H35YNm_<MpO~4kwAy!BDmmg_j}NysX~>E4&Jko_tH=^ckO^GEt3p_y?A2U&3|6Ji$R5K?@8p}?0DA^~F1Y|!pBWxIO'
        b'JHGDj&lq3-v<8VKZ{d^NAQBlgbM$-7&>p(KmN)furcE8g;Wx3+RY}yp<6;+oP~y>Mj9O?>ezG--lb@{nGLwW0FAo7=xyk}hV'
        b'P>!O(CzxMJR4)-n(&UDvWK-G~9?IzU`Mc(0lezoSw@79m~XXvS4T8xI`OcHa!xZF9@A(<uMA75ox`c2Yi0Ya2Qx?o3y}{z(I'
        b'-NQXNDwK7o)q1olx)_J08rt2UVMGr%!YW{WN+9Z%)AVqnr#SJf_rE}uhzfoSync2yt~MO0WVv>f5}NZ~rjF%kN$fl)!1-^^o'
        b'U_vD^kLV$x_I#*Bsvzw={n$kv;l5<kR>YBZrX(nb6m$q|@K=ak2k~L^9vg7Yz0?8%y612NFd~>pF2^ew~Nr<7$_k0^$FNp3r'
        b'7b^wpQ!1{!L$SF$u15$Mc$Lnrf)T~Zu{sR&GKfk#M_|RV3v-GAjRsc_{$xO?+s5z-G(pM03&OZQ+<WC;267}1o+>86utvU^0'
        b'bYrk^I9N4e{<m{4Bs?0Zx>+A#oeyi6iohAOi+Q0jzQge_zsoN+Hkg3v+xhlfa~-yBk+M|%Mgpg$nqRve<tqz6)h5i5IHLDu7'
        b'W1l@`7nG(N%4_5JW)4{T6vXjM!o@s0-k0XjroX%VUikzXQJe5XxtZ=-;&Ey#)j1?u7YYCD3i~t!KFi`U^Phju8c|gZzy*kW?'
        b'{S=nd#`@F;&U9}c*C6l^BYu*3S=H4>etAH3)y5RV6|sgW3DTj9QswspF%Z_XhxS9APKk}S3uzByaNjphvob?w}cQ`!1X8wOr'
        b'pe9nVhPknR40Xk0}Q!vJX{PUin^3bi6Q#C>p4DoRd?U1q+f}au?f#QRjyjV21Vum8nr^@r&Z5o*y|1LVW1f2(T_6`cc!04R&'
        b'YoRuCW_l&?U79g_0xpGRTQZUL<jtfz;?l4APid<)?VK>X7}TFW=l8}HJ7SaGBZkP2ma9`RMs;Pe(W}Yz_z~uR#~3_c8B^NO='
        b'2fmLi!odL%+_;5sQH-p5G^CGx5Pup93@UBWEhDVYyjOUqm#90qOQl&N87;p<r@b`3~^rRMH71oZvB?ULb)yPLZbjHjaJ3p6T'
        b'$L1vL3v&N2|BrEj|Y$Osfh<D0IBAO!x~M{C^pWUV_=J*DujdQKPt|6hQ0hBDFOTo4RSwvj6`x7TTp61{0WEyxsIFqMd@5>}m'
        b'qCtjyGyAhVTc9yd;&eq%ELSTbJY6hpi2jb;1-n0=(emk<Ws&gs4!NH;i}avx^RF6LZ9qXOPv4iu_*aF#L&u-vNwmr(4&nG=N'
        b's2G`$|rt@jMa>uJnIIw=#SRX?3VeW^jkYAj<ITj+0E><RhJ-sRZCiI6SI%;CN;~jA}1NI)*G*yGZTD7iq&^?Da&VXqBw?~Yz'
        b'l2s*mcrF?*(v78~(#4+iP(BLKDc<)UDva`%^pL=svuKYKOl$3X{slDz3eG;E57TqZ6Gm*CWA^7S5B?&q$VPD>(#vtN2j+_UO'
        b'1d%7kP#}+OTgsKs3l9W@w}M;&9GgE_MdLIgM3dVab<c2xwEw>kYHcwWuva5?3Ew}no_KL(`;PT(!>f8gs5lHpG(j%p?{+(H`'
        b'*NttcfSVay;RP0M0f0F?$febBXsw4#e~)%@z2c8_#CUuC}EEHdn`;SzZvy*-^0tbwoE*7BkS;W8pPNS}*eVC4?agmG0f;ix{'
        b'PH(@2Slc^eX0>x9s-)0Qij1O?f{u96t{Y|Sk?Em7C<S~@UjHu$ro5{B!HMa7-K{D`|jvm{#i9Qa|+3o3hxgH$jj$jP0aET!~'
        b'88wt>z%f7W1l~iu!Zj!@+jo)`A6ZoyFW%EwD%s*L(na%|@iwiApp-+C5wI}8uKWyXX2^C?4!5wJmwO5{tRs#$!8xpFo4W@LX'
        b'P092hYbMmBw-03C!0A1S^Z9UE{9I@nt;!NroM5^%mb{91gA#{1i#z@=nAoL#wK*+{`i%XbrbQq~XhKN^FW4U);sTTl3NjI-6'
        b'Oq39Mm;B7aZ$_8pSD2_3OckscXZ`F_(2dI9pV<!(w@Cgp(}-e1&-p17ceH-zy1`78T)NQX>_YOawYA8+&3=WeCXIXZZkm}0n'
        b'$!p9Sg&GPgFIFVw@y$(cY2I*s9SRa&Nj1S)kkj?e+&0mW#jEJi^9?27wpd1hy7tRG0`u%3X)m9+=6q$v2+PLL+%S2NApcl9h'
        b'NcfMa$lkwQ=1y$n496L<Ylqdn`=z?`vAy5b5=&MqS$A+Kona;Tkhi(^C0?VS(2!8laVNfrAKhiO+MX5RMQ{e};hnm_D1FN|I'
        b'abq9**nYG<PkGGDf?~$+cm>o|R=0$r+9RouG!(O&&(VoF^_qil3=o;OyMFW#8zeRM=bvG0r3c$)%<Xwd38mynY*bwQw_^K+l'
        b'P7Ua<XJekC!m)i4z;{QqF9fxkUEXHMV)yL_cghX1!8z!yC4nnQ2T@O2H%|x`YhywAC%H+)O76J#x&-#Ty}VbMgryEswVHHh('
        b'vc%EerJ-%N)pFZQj;iNBw6g<K@wJwaaL=A-B?{#hNUk*#QG^AtAeAwSq|9O%q`C2>=o*#ECWBhSmSz=0N=9syg{5?Hhm&p3-'
        b'yhXtd@#lH4oRWNd`2CKEED`@fTkU=?lSx*d%K?CVMIi^ApJXyNkP)!oH{e-&+CVf8|mn<gYWiLEy+-!---c$jeebrvwR$l*~'
        b'lHxkvbb3#5^I<Yd8n{Li!;<gpoz@>roakN@9#48s>5xRBT_RX<0Kz@jZT)>;zK?{dz^5*zOwU1S8<ca--r?KT?cv$cb12fpS'
        b'DRl))*-Cy$JD0f@?1kHETl5IXhsCK2CNk^dyZ_6G!b+$0p&G4h~Wl4i9L3F;8`#FPF5q-nE(FC-(e?KOUDeFx-7XkeFxxhmS'
        b'jb<JgjuHQxXm#=1OXVmGwniZuqK0O}dd=7nbg0svLbc=jLus|7`Uf`-5|GzZT1kLS{-!E7%osW|=FtT!D$6#CV0YckNhu+)Q'
        b'z`yyfnvRNgQ_YRUA=e<HwW|X$}7?C<;juEheEXH>uf$8s}B8B%WA5i*~ZMn57e+jUkmLkU)5Uh!U*s3R7Gqu?zr)dfb2Q^=U'
        b'A8{SXpJ^itZ;RrgRDLaeu0ni#{3Wee4MAR4~@~DuI7S7CvpFc}^i<bEp*hM2LQm;{o*!{n{ZUW!&5B#BkvEY2Pdo@_g*yyJA'
        b'><^>!<6kh%5MCJB#t?ulw3Flzf5=1l^X#O}Pj$3WKT_zL=|J+9sSO6TdGeeb-Fv(VZ7y|FBbiRa|=M+tl+Fk<$N1@_8X1<F`'
        b'Dq_|975C>LUDQc)-QF*(~5(*PvY^`UpAc0r^#xi8z>iD3bi?*zXPkwQu#`5*Lwk&YVI1|YWm78bxiJ)8AjG!BV1I2r`ULbIR'
        b'^vA6_6uMWg)v9CQsv9fUun;>Z_BYWGrpY>43@bc@yEF;pn<Mn`of`7xoxW7aO$|0lN<wRYzq31ZoZhKk1w;PdnoS_n(t?j0d'
        b'<WF(i*VTV$Q!zI!(B}}(loiVM}Jm<|7^~n3JwVeUX`TKMXb}}7>RslTOUppL8I)O_FFjeX(*vvA7wW1h*^;EVZkizCO!6Ndh'
        b'-ioUGC$ueJioWLDx@O3^R|eO=l2bQ1LZ$E$VPhtltf2sq$@(7K=7&M*YP!c(yLn6vvSAEpupVY?T_{R4$1A5Vm6-U`)J|TnG'
        b'cknp9;rV#>FewL2+j8q!+KMsq=J*LnO{?N6>r=f-5Yb(qG&-g@)b`~WrUmpJtRJFw-Z9xjdVncFRdG0q>~YXR78(g@Umpsjm'
        b'W0)*?Gv{?y7L0JbxP{8feYB@dBn3(;Sqa?KUXF5`7#~Ws4M)#<`Y}B4U_2d4kW6*!@UthCb4jrS(zogl_pU%g*d-7!7lhFEd'
        b'SoS663m)nApg?6P!9@W5jg}L7yy*DjW;nk%+*-NYa~`Ozku8}AAvz}e*%)R}{`5J*5l_uM4$%GkB6S>%WWD#%0h~3IF?vr3_'
        b'(X2KmWFrX!E-xllAf72p@fxNrVbAiXuMZxoCHwWUa!mpQfT*riT=F<b=h`U%TsesfWX;<Cfhv;Oh2{kU;)A`<M>*{fwRZkYk'
        b'AP+zVqv~1SG3AY>Wc6nHL%MVCDBs!y7tdh2C32pu?F}X;|5^ev2|<<a=AmI|NK@%4@9qZ%1=>Ej@e|ZvV`Twnqw99yv{*mD;'
        b'ugBY-X<MwM^Fk&8<(Jc+=J)2Cf-tKlm7%oFozSgw^jw1pcY_RAJ#pn_8C9u9$?>Df0)3dxAq!#CI{rdYv><bc#gyOl=Br%0@'
        b'HCsAuK_1zdZ`cPMYS`+A19pE=g!0hX6?kYU>oVRd^9=6FResNX@jpj$JXAoVoHtH()Ki@^@pq86qJI%+O+ZQi?^h6ms`9<ZT'
        b'VAtbQ4lpwAbSxh)UcJ(Bo*T0>`zHkm7@KUT0mr%xAHD%Pn<ZxPb7QZ<rb~nb_J2_@rztrnfoIwgBy7TL{J>+qIsXK(Hz()J0'
        b'oH<PF&+rMeqv!6aw^*A(S)gXpSIe-O1M&DiFNxEw)M`z&K@_1-y}X!f03F*Ku;o7uZ)H}RUK%{rBeBICEZiXws=no0s7BWo('
        b'h0anfPK}Y<s2I$N&tx(?;bH7&!DLEr*Hv4$lsrW<sZ_<#&H*{hAgoj{y=FdW1+g;LF;#2xEzTIa?^yN_^p3D*`!RIzOL7%c`'
        b'1rq9k&0_(nxY$ol)+-4NYc9w)6J&{AFK@huv~N4~Fmi_r7n!5<4|3D>nNSweJN`qbhxs!ylg{8c>^biOaEk3;AEOs(4-G{51'
        b'ee2fRH4cxp{2#nS7N%JS5(s9*PDK;JKUMWUmx`9z|hZ+QMZ+9;EAE_qn8NOS=#<&TK8|rKn%vkX$oP!Df*$4i1Eqg`Ky2<tK'
        b'CIWN*I=Zb_L$RdqLQ>o?Tj26l5eKr)eP2j`i~Fv?5)dkQ^;;YVUkWrSF~D=G>cB>Dw<vqR3LTej(jDVKce25l4)$D%%k!d5t'
        b'!TUlhl5r_;oUdsyf5eKT7`pm-Z_df|NDsuE>+;v|693fs*q+nt)hta9sq86A|eY>i|1p$JdLBBQga^=pfLYgL?~!+w;k@nQl'
        b'7dmGqgKt@-r*Yf?C#FbDsa|C)1Mn&j3PdoHw^R#+Xc;5~DNKjYt*Re7|25kdyHX|M-|4?v27)n+BtaOPK$SvnGYZOxwI`e~}'
        b'l#{A^h`boUN{{V!I^Z#Tv93s>#aU2#Oxr9W8`3$}f>j*&qB;TJDb-OxS#<nfbiTv(r3eeev9FxGwg<&4u*DZi%>_R9$UTdQH'
        b'%;mWpCRv13qg!~ltzdc^02-vVg{*o;(&OVtc9oEIth7msh8>r)Tz}qwgPqb6Q)daSMd+6H=V*HL0=^Yo)+^@UclZpM_ht?Dd'
        b'F*y~jZ)Hi6IqYy~Oh|{s%~NOi4wG2)QTv^@5E^ldH_uZ=t7Qv~@7ZC&uhi?;Rj~8(4)25`*u7kIQJpNaa?z@)!3_)y82{sLw'
        b'iNBY6&qzB8t?J<-O6FI0-XP|wnxZ|g#77GES&WMzdi;=D4+J(PoW#$IXvQsJA(F?_w8r;pZM!~<S)%Irwu-7UO=Om?n|>Q=7'
        b'`=GLR^v#<KZPY*3;UA^0@*`@Y3)r<-z2Kcl0fm;Ldlfm~?*3`u6p>gfN<(2_DZ&q>qp6?K@95<=WP9n0`-dLz^lDSKb;I#Rv'
        b'H*<SA9;JKQ!EOfhp?en^VD)2{TQ!dVw(X2PR<!EqMJEYV!|pG6^*nj{TAi7}WX3pIM~3KQt#cR~Gi3cXwNKVKXkdo;rp%EI8'
        b'*tyPaC>8-E+^A&Kzx0kz5%3yq*_nZ0p=$14qc#OsLSGjgvha@r9q-<JI1qUr7_s<wHQ|=WCR4qajh^_Rz%S$&O1Xs(V+9@ZE'
        b'Z@hSMYC4Hx(;E{MO*l+GlkRJ&Qgm1u{Or7rjWRZmZ^m0PXZP1T)jy_X{bA6qB3}H^-|U=7K;onCPN~S3S=(;+3I}V(Czdd=W'
        b'%=mn>L>J#O>4cg>5C4Ywc-EY4F@f25(afq|J@zl+p5s_B=+(hq|?WPQ)2&6Cv3J8zdAg+`c4ZSze|d&E2Y6#wDK%q!pCQ)cJ'
        b'N_-)NTL$B(6H;X}Lik-(Hv)wlzk+x;JF7Em~Wi-ae1+t<Ns8L4HUghyGRp_qFqnOXv$9TG&3$tQJHi)l>!=J$@gi$7GJ_-Ca'
        b'xo$rRYRrhD%~ItLYh+u3A}h06(<)f6hWzWH=o_`j#(vs9;)9f+lEHkS-+X|R?2XY@l7^<!28Q^@uBal3#2lk?3Cc?3%<#6Az'
        b'OF*(<swVtFcduG^Ob>^e3nq%hK0$BZayU3Ugc0Hb~Pz4lOGGo|z5!-T<zpkg4!EYrW4pk8J)w%w&Vujp?RUaGGKu+rRXJKZF'
        b'Vk2KuBf;#R`?Bw(G{N*+o_>CbD#bM2<D}P7PcqkYCzoz8pm19M`<J{Um|<q}w_}h7WzoNdOCneAFwN9PzUvn)=KK90c7kg!('
        b'Qh&R(vBbVBv5}kuCr$e@;P*D2_pWX?q466^qG}vA|xtp<sI3>_`g%h@aEgDfNzc{B$qD+naS1cI&AsubI@Iu>EhP9HqM`k7v'
        b')!IWpHD-fb5{H1Nyj!W!S%FraIwvzeEBLT<^D)J%Xw8H~d@3L#1~-VK9qimi9S*-(1K*`;9f9)e@QS+Vc)B<?t|TTO<?K(d3'
        b'e%{uRe5T;ZB`a4;0|ZtJDRGWjC!e}3ojZ{Lrv%5;{}b1rF>LigaH`d=>e#!nw^63oGA?}K~lNVGq&>E7aP=*Up8{iaCotoo>'
        b'Ih2`7#{G@d#s<w}p8(W(<jE2l-R*s(yJM#mWgGpC5|Bhr}2ScuxHWPi>8%-`7{`W+t?_xzm=Xvx<^|Nz>+_*8Pbe^bpAG6IP'
        b'&^hQKiP2K$Ug$@mSkVI~2@dYs)AL8(0{gC6DjXAFW(W?*-Vq_t**vzXcmtO7+ZP=zK!5HXv%cZXXeqyl`x*puZ)_PMlta%_b'
        b'FEX$7Ho_i3RN$|iJ6pBvfT7ddzNuO`*(ADo?YT3Gq*aci|YkJ-}T8So(zmNwYaiLf_YhUP<7!b6W2ZGKfD#0PT<U_>l8#?{t'
        b'YW`QBZPj{)4rsRvYl;x;&Od?UCM0ps&1<{!ddB=-KGtA&23i2U}@bUe&Qu`I9iSR`%iZ$XW)rzg08~p3AiD)h=G{L}7#4ROJ'
        b'E^&H03kjrlRYY+K|(2EHBYa+i`vysLUUP8J1|U30<}QAxb7{yr03E<D>#L&)UDn{V|53Q4Z0aq+}RE_-W%MNGlR+e3&W1h$q'
        b'1d#Et}D?>ml4rd82Rlah}`6%|x<u<2rWu!MaxGxt6Wakxj@#9;?E5o}OsP?Hu)AAEu44k{$kEEM%m+KT(oR4p%t)u(4HBwuJ'
        b'(01FOC+mUvDBi(k-Z}!)R`>mBG)9)L4r{e2_Qjv=+oOQTwAOrZ6UAxLO(NKjZdU(WK_>^i?<`{dpL)GJ{9g4Xn;BW^@=ufgj'
        b'}ce_y8o7shzNf)w%`oi<QIC2Vr>g&v%@k-vYYhMU_NBjhd%Y;!Ow;(Je;M_YS2&RWdNp@AAjmjKuAZzvrQOb`RiZDCwrzG1('
        b'dO`Dnog*G=?hW`LYDDUxQh;5SYesVhf&i5LjCt;gif_27ABz;KC$PW$BKsMe@vvKW>rx_EMOV91<dB!xT99w!Y^jf#2OTY>n'
        b'q*Nglt9(j|~;@!`6ObVdJL;Hq<*@Fp8Nz8l@`JG<?FO-FQV_k0Rd-QS4j>}2Y!(>_-hKrt`cd^W$agM}lqgQHmz&~)^Vr68^'
        b'lp0jo_edtJNfbUlb^w94=!EBpDtrX}Ym>O-Z|5io8z6E**83cA5{=8=AE9_Z&UivIO#m|ckH#uW!Sx8F~9|jHn&b}y*$#3|k'
        b'<cgUQh6BM<85E`q%)PD`j`qh_&gdYn-uwE<M;mPZbn3%GMKt$3(6A-}qiUyExhF7Tfz8yjILvXrllgQvR;Z|Y4<M>M_>r<e4'
        b'r@i0&&){U?D2_fQGhnBr?#w+#xp@%Jq^pTw~<rMNI;ME<yYe=`o8|N&Ce;w`P+J-0?8NFziRl=YKA>g$%FBCyRHF&_nkgIeZ'
        b'q%pi^CQekT{^*{-75BQNfQ7IWjn{yz$DVpL8+GO5a?Ir)9VmJb9R`e3Mltkp!P54Ea3F)iY5p<NT{%`J6iHUt9fDfytbmBWc'
        b'erpkaBCdw0Th^s1=LJi%s~Zfh0|RH6mSt|m050s{kFsz<n)rlmjQc-7d*w$=D6E{b9c;<vsQz?j$CyCc~!ZKlJ=X8PQ;o3~1'
        b'hz;l<HU3ObxcKfG$wpmQt4=i~ZMgD6CM+FI{IUi^0oG3vHv~O$2Vy1ilSpV+<nl>#>pBR<0FpEpBQHX>7<#ln-D6GwYs<aR='
        b'YCL;)3kz$1uFZWY{l8{7km)qmgVCa?9tpIp#wLKeE&+TW^~?hQr|q1qMWWq+nR&N!KL;?ShMzSZv8K7MQ_@d*g#f4t<WtA+!'
        b'`40jR_`h_z2%`zAs>5{`gj;}E+)v+>7n2IjI9G7-E106;>JqZl`Hk-QLgdO7uETgvEXIPu}|od?6EaK;D0yFmi1c4A($0rS@'
        b'o&3ckF+=r#6}!n*vt2)+J;5%OYiI3aPJ4-QE%S+epJJL<?hqH-4=T)`}Sp>L{W9dh3T@`0$1Ml0zN@#J{mCuf~w91J_>jqQb'
        b'5&xh@N4s(`AiTmXrQnm;-h31Ul$jqz(23^dbJqZ8QaBl#QnU9fyrn3WU43c@C38iO_-EAv^3T<eyNjIhy{k8M;YhmV#e2kA*'
        b';ov6&NVrk4|W{SMx;IBm9a-B6etPyl#aS~<+SyWduvDSRyT^m3hw_Z`%%aHmGKboRVrp5Wq+(`0C?90qyHrcc^$ggBD$I6KE'
        b'%rOFs%C8HormgX&zbBk%G<c3!m!3fIbP=jg#fYn2Qr!zMDTCWulfc2HucAZwFnq7sq8we+kz04IlKejh>hf#QeTN7}4Gif#U'
        b'kJ61PI)QJgpSSmzfLl6&@?2he;)=M{;Ie=kXbr4QfjWoU_PqbpYxRlZh+g3<M!&vQoV6-aw`_;s$6SXh<mA3?ge_7^Gk2Kg-'
        b'+`8yD(P{Ywmu#d65qtuN6G;`Ho3X51e5f$GR=gO8*|fNsXQRt}CHsL*4Ujip(}4v7wTs1XlcgHlCw`lROuHJ~u(q%RbeQANM'
        b'BBW*JFgw2z?CV;N>qbd}dL+Lo3c4-TKU!0N+Q!u3l~$>x5q1_z^SHWq1GBgdt(Aiy6DV+C`P&Li2C#&tm&{l^MBLK$fJ$!FW'
        b'wC74)GxVMYqK+9n>8GdH@^@JWLCOx<t-sr>%<G^lGSVNxK@bTLo3m1}3br0NkF8aUW`CzW|vxLA85qXyJThX{VypT?;o==vD'
        b'dL}YkTUL%5(Y(n1n0RZqG_y-r{cUy-iFQE&2PXWnAtv{(O&}_i4ktKM;P_i?XzqV6jy}sii<)X;@)pyhdSYl9pze5w9~1UH&'
        b'{J59McXdtinB0Gc4M530&PMcK5|%yW3mFj9;RU8@AW@2v@pt~+43U|TPMCRdTTM=eT}0u6aAk%To01P>Hf1Z7h+ILUP@(y0+'
        b'0ezVG+!Zk(x`v^knt~N<G}l#|#pi6C*LmW+v@F?X~tMf%*gTt6n)^E%Sccb{S?9f6NxU+XPOEJC?7ZVQpRS$i=~K=Hx>c+N|'
        b'w6KDKcOnoOLuDMKu}ns%*<g%Ot)sb}S5Z>i7n6}Ra}v`rq)$H|n#eu2Nxa<9drhr;0eS=#V5Q%mZF{8t5fh(iZ!3#E{AcgxE'
        b'IJ~%efvAWk1xddlLRm!mGV9ZwUW4QDR@${oSK1w@Vf9@wH$1Z4EB9D_2oYuW!IH)Q*uUP;`Oy-`<pplZjSuV#Mn!>AWP0;*;'
        b'P>d(RbhLfZzRig)ipN(b64;oU|7pnU0aBOQJZ<Kvbjg+BcZPW}c(wLZCPkY!b2zY<nNaPawUeTq9pgfD2@kW&NNJ(0AOmy7='
        b'f^4zqCna`8_FAPiaJnS2;G&BZCbsIDN=M?b4HxN-1`0iVK&z3^9vsg$An)Jrkfp^eccMJp%w(Q_E=Nzr)J{6o9RZ$tCVCWgo'
        b'ebPpuwgldHGnHF8Y3uzp<MSHEJ`BWx26AMaI0Y4VxZsU-E^8jsK6UFAt~cjoP-)IeV>Ro`;aknWtn5nIlq}Nf9L>l_Vrdk_s'
        b'V7l1d0Ek|au{l7ys4k|aq&B}FBD`@HW@-*<g~J=fl6uV+}#TI;^=v!6rjs^McK^n5T{ufvVC+Xb!MRValal$7ux9U|=KtE}q'
        b'*4e1l!5eT&$lj3SLP~q`Dp$uT^sa*G48+eMs#MZ8bh;4lLUoEBvP7t}vBrtIx$LmWr35i0R`QLFv!||ar1yPXPvE!x>KZqO}'
        b'-du4Ex;SpV9gzVJd5`A{1R-_hl|N1V;8Ztwp^64<Ms|hP>0tZO=e(&rWIoS%^IH(Mr7l$4V~fS7k6Isp2B4uakQakcy30!YF'
        b'SQ94cQ2N7gA-?&diHT}(Ol(SMR7=O?{*$_NEA~sGf{+D(*C%y1UOv(G_yVgJQ~gwcz=L!FAj6Lm;d}%+i`D~A*{OD`DXQXfE'
        b'k&VQb{QKrpbPm0kWGU%O+jHCcTgrDgylhFE<s6fX7GeJ+1DL@0^#maRJE;?~W0nLUhyk!dh6DJNZ|JB4VLU{<{>>LU(4@&`B'
        b'Do1+igKB}P|294?iliUfJ4saO?4&-le%mYcIYd`b7NDicg2PQ2`6K$ZNeb-x~v30}(vPeJM_DTW0BM%mFA$ODrJ9rI7qp+de'
        b'SF4hXh!>_+~p`h3K&ImAI)n7HszxE)X$ng1m0FsJUFJ37LzV@!(V#}d_Z`kI8GGLPvWi8DIX<x2iq8M-Z;;kyusxT;jkYk4('
        b'SV(Y$$%=yCkZ0B|5|d)M41yMMqt4i`?Y=kug<F=QsPB3P#B-%x8`6XyzaI@97x*s*L9M3qRhtqFC=HG2%R|n%VeC9EQc~|(O'
        b'bbYPC;PT*Vn^TAh4X7@z>(h(^MH<b+<uuC2+%O0d-&0AO#&3XMt5)uLab)?5ycn41`6_ya^QI8`k%OY$ka%gzde^qr$Jh$wH'
        b't&+aQ1PN|B7mR>cw%Y0GkeeFtMa2lD1plik(7^5wmhtV6)!%sCW?;g~+^_+Q9(byo<758UGipUexXJ76jO<5^(6=zq_fiCpO'
        b'TiNPFhCo}!uA>Do(!`JwbN-t*=HT3YgR!6m>)YxdR?f%fQ}0fq>4XjufE3xdjlEcw@TSjTy8X~t#vL7P#CVo+EUb7`ys^Twr'
        b're;=g75BuNFDI{c8>pi<C1&Y^4GtKJ2(f6avyflnGqoc66gaEe9u??<5z%z|lcAWHRGL%Y&*sd?tnv|@VJ;^*N31wkJhi_9n'
        b'K4WHnpBN_Y8puqPro2<1cp@kWf^H>E1@WMU<~E-@o(ynvvXxCoNV>di%NYUi+g|a*#|i^WKcuAC&>(Tq@;r7D1DE_&X^Ny+k'
        b'w9<dF&@a@G!^eD4<idsm#Y(yy|%@*!3c)Z7hZCpLu1M1u)Q?QlTAM!Hbj7p5Iyjq5*f<ddbta7oNP8{5YW`D25S(69$7vUSA'
        b'gPszc2yku<FZHRk1O}_DxhG&FK(ywkO~07*zg9-h$lNA6yVV%SS+d?Cl3qG>}%ewHs%GZ(PQiwOgR!_I3BoT)6z{Am3YV2Bx'
        b'-#Sicvc$Yn?$L+v_2s)>cC2SbOBk^7;I;H2R7{f-o{MIL?knj1p{&R&)gBG6;{m|W-y0!B_vi7XR_B-;$p6B5Al%ix@~K3JT'
        b'Yczl}&%8H&8S#wh{&2e!a54P_ZPLb2$gr;k|^Vk4-B?FoL^MP+$WNFv}Ol{x8|M~#|-PR%8dA1;RVY{Z1C`g%@N8F^m<e7iW'
        b'ngg0ne>*A4HMe#%+o|*fUUd8RhrjtL9s71Le>@PU;ks5qf1gZV_>vnj6n6l+B5!B3$3WZPhE~!9#-qF1VyOvLH*je!f$Z8ny'
        b'1iDU*2|OY#K?rJ%qO?u*VVGqhva~^x4?dzGALfYFE7uJU5ckX&V?|*;hy#S8}gX#ceA*ZmjDq%`==RnaN$u|UMEG?C%8x3K*'
        b'!JH+4_|In;<AM1#!;vLA@rBQ1aqTKR0lRKKr}J1cbUSpa0GYaaaDdS_`4{*3)+jKhYsNK_xt17BZrg4KD~m<3WWYij%plOP{'
        b'o%lL6e{y~WYOvMBh|4H{J1uFEyxA~nRh`Llq*u|o5M9x~6CDA!8TK<d(?gqXQXh(C_a^oLOjB)UXldeb~;m|Xo}-B#FUsa`W'
        b'iLYlVut%!qAbn4j|PbOrfl+B}nQ2OencY`z-5%TZtp9fY;3I`>GAS29Tuf|Cj`g6xf#|bh|SlDS%{BZB>j}*Jge8_LJg#a&6'
        b'GTAy021~~5)M>zob$o>4Fx!y7q)nOBVqbQ!39N>zxMQtwXrB3!OZRDH)tKk&MWFW}-~JL+JNdU7sH&k2`6zjYDy24;G$Xne%'
        b'vHkWm-MwqMIddNU(=KxREZCo-)2Hp&Z}@kCh$EAyvfc0FR#P?Yoo!!>x;1bP1v@Dt##`jm_AduaHkaX$7P@UDFaF(x2#O1!L'
        b';&{)+zz=dHZ7rIe5O-*|x<2Qe|R3tFlAG)#}1WqR_9Z($@wcEwMVsL;|E_OVb_aL%ST)<O~mpNJ%nx(<z43RJ(U{4sN6y?tK'
        b'k%C;6V)1#X5^wE#_icZhaXe8Hy(?KY;uy#QLVe^-vsL6?J5@B<B+p3&Bp2}3sDrZz1e&}eMlRRA#b;JUbrBs?!!wC4^3q*Sj'
        b'4=yClAr|7cj9{uVq8h#nNYV=`}Ad7A+o<0QC^-nT-tiijxH)p|oh)_@aWrg4vsb10qIMUNIvwegG;JwMot3e>oX@Fe_jLnT('
        b'P8dUr@zM2OT%b{v_ES)vQj=Mp9LN%>nfoJYa8co_-I{Q)Ji2$j><s7`wdk(khs%wBX&*PEZ@Qg0q0JJoLQ)a-1VnzE|JH;CE'
        b'r&hDSJPmE!#a;5rW4Iv#*=jLR{dbOYaWPyyDN|?2BRsTFV#s?jrDO+8R%az@c6Y0)E=^l*d-73i&CGJ1;ZErn_Tx7LUAD<F*'
        b'XmLw{0EHqd{rv)z6yjIGVCE`d0vjNcGLqO8k`l&Q+(3!021o&2k2;t5MX^;e|5EKMRx$DM?}Ycl7~kq(jFCKVaLvJoXtefOR'
        b'j8PAmO{4v7naa1Eo|bGqCq!kxK!zuIF4mJO16HWVEVb+^nPQU+!qyHaH?G6R3=G)&PkF7ed%sI>&lDlL&dCV((9ti5%ZfG!2'
        b'@J=v6=lIQQ*L6N}~J#Ez_nW3^{tPc7<o3E{Pgdz8~IB5n-j#<16G^D{$UM;c09+W-_?Yt<4#u0>TB$b$nj^~mTM5r-;_ODul'
        b'v4R!d>7E4e>=^kj<^~fhJ-TyQUt52Te@5Y;(kI!Eeq0y_KD(ASBSf?xd~#bHij*B9(=@Q-ll6~nrZn(7BeLPeVM<!cn;KE+J'
        b'bb8pS=&SKX1iMBO<`y62Iae}aVR%uc@MB-ZTG`V0c|AkaN3;RBmf$Arxi}iLC<IxPb@%f^rHPem6&vb!{P2Bf-)^yw>29ylo'
        b'w2OOF~@cUJZ(z7r)(UA1qIWPRsx=9W=6we+g5uo36j<3PlCX3ciY}QJ=Y0$5D*QQshS&qQyD0H}8S<R~NY?`RyR`?^dNL5+r'
        b'x2cOIdGh#TpeO@K!kuY3v(HC*0~=FO*q>`8f9J`EhwzkTA-BPD<NtT+sLbz)x^a#DS-df#6NQUmXn9=k*J8D5p4f;`bW&(5E'
        b'q!)$Z+gL@1rbjq&==}?SsCfY|=0rC!9==r%CX1^x14C+GjnF}TKdysn9dq9T<;qI##IzrIj%AWplA>?W2t8=kq?81{$4q*()'
        b'_H&ZLF}S~#XRi|-6Ec@Axk{C$(Ujm9$peu0*vHRCn~KX`?qd?v%}1{i^r^-!o8}GUi6=~~Y2bVK!azR(dJeN+)U=RC{Me-vd'
        b'kFY4z$v`Ijxwxg7c_?MH|yWzvEI1-lu;U`go3BavmVxKv+i%P{1Cgh;0`xJ?_jADT@g-NXFlw-#mK|<HLkm8P>n;yT9IV^>o'
        b'FS>a8tTFy+xno7}&7<0o9pInYtc9#_nAi0uXv}sde!(s>CVpZ)4)j0psmS3kZmfA!UP^P~+U9<Ng7DF`ebMBI(QY`IvyAJCZ'
        b'~{rVx<9wQ|i8KWN+c(Bd$O0#}Xd9zGI*$Q>OAz9&P|8$%I6)~gM9jvdZCP*Id?ZYarWKJ+_a_G0a*sOPLV91g1XwG8N9dGew'
        b'860mydmgNLwZcy^hOlYP@4S(2(4CV9-<y{12d5Cv_on^tAI^4GuvwAQeDilvtSlNT(`owk9l=AEN`caLGdd8}=Tn=GYu2XTA'
        b'9c49%SS|zBR3v+Hcxl){p=I|o0^mX!4oiW2tfEQI0!S+!G`&th!$fej2?u;oO;n~-N9>|6Hx78gx^m$k<2;b2bn3VZ#T;#?4'
        b'IYd^s-eIsIU2ahEnqLAfkoC3{1S%nleT4l0K~#MKYnZg=BL<AKjkPpkDrf8=vVl<bb~xZ>Yf%peuElsVwnN~zpksijL`z-j+'
        b'$(NB@phZPtO$xDaDW{3zaB4=}ti=I0|mr^dSINY`^<$-~vn+_57sRQe4mZ)9ZX7PFe3bmmajZ^QjCDQa3NAD!a{H8P9C%qDp'
        b'Yg7Danys$})Zb*A)F;x-`fb@*G>%Z%&?zB7^#_Mr952MYCGmt4^@rk=8I$m?K0^!`f%oA|*yDL?UrEp^xb{A@Bic=I{m3zo;'
        b'TY{L7Lz5ujeDb1{8!f=l{uOUSzf-Ng2S3qf@iNP^G3J${Wbe(0r|LjsM=LYc&a(B1vf@Y;zwpL4gDBW66V@BYR&=So;PD%xK'
        b'FFJCNfFk+#?>@1<DHSS=rV(hS{c`s!C5m?V9_QN22Y<EHWs=!3jIG`4#bN?vBV58n0Mw)h@3=A`!RS~}DV;KPk??pyfYgIe$'
        b'^;iRcm-?2YB>D6<SoHyzUbm~M7V8c{E8BI+r=Fh9O1@MtBdOlmQmAZ%bSi7#ZbYEp}YNQQ07wbOMwI04sy!*8p67`ME0t5oF'
        b'15|cw0;ZC;F?}CMhzlSj0D!Dkj&Wx1`Y_r)A)K(n;`+{JXkIgi7@Jo|4(9XSi|2r*;A&&L7S+R>tC_1(&x?P=m#-aZe`E$@T'
        b'krp&bOYC1>-p&j*3bes4PwaN1J!QEoR(6x7o%^TA~N!;5KxR5ch%=2wRL7v7^P=IFGcMrchb1HMd4Z+gwD2J`RxxnSRz{{Og'
        b'>f}z|cNz`5Sj3x(gSu(EHVFZ4>uKMTHz(AU9?@DXX`ZUh-O%VpZnmBD2rjSOaR<D3+&YkzI0FjtQZl2a;WW)x)-_UU-&FUFH'
        b'&hAdvWr#AVK2wgp0BGc@*b&*w0-={wMnN}iTaYUsiuCRfq06$S^SR?C4MHVb^S=C{QuN^S&Ow;ryy>!YKFB_{W965b?%Ktt='
        b')m)_lli(GVi%su=w~IU!`^+41gK0LoYmt4rS5<fFLg)_u79;v2KXditP~a|XR-~9f8zL)SZ|Y50&3$<;OJHuzxB!Os6RE*3*'
        b'jUos_!KuLdMW`Q-AG2CWzR0M+$O-WOByLTRLU<vBy4*z?{7~Ay&(1kZtJy%yk%s*9|KzW4(${;CMj=ZJN@BGAU``n}3+M=m2'
        b'%Mu-7VpMkQ`xE#FEwo3>f455QE){k*9NxHw6I7YW68Y2-QvmDJHghvd<bp>?cBmWE9SlZbil1eks064^uHo$NJJ20QTX46Ub'
        b'XM1g~bOhF)YC9jsw34{JEE8(5ke^=CyJBRluQJ&Pj_WVIHge^bJ{+<^W-pew3Fa>+}Z_Qv+gEJl9omMW#1UtTc-E0Jvqt2yQ'
        b'3Mj^<=`<ZI0BkRY)b-V=yN`1;p0Tq3G2h8p8u)8V?pZ1YSNg>sTyVv8&J~w7no~vZN&2!0)_czE?e0QM2tAsTxLgPloQiHl$'
        b'^I(|o$lfK?{Z*%$3f40Euii6ry>~oHorX;I>E9$mwA#M#6Nlt3uZ$6`TRCfJ<9S}n^-yxk^(Pm+GkCkWn@28z-or(hhb$JOb'
        b'c=3pW9D{CfqPv3E8JKw6qq0<3f8ezKc}a#@`E7hQyBi23v0^diwqHGD^_B`M}$>f`GGcHmMkKVw!@C_gzXA6z!|ie+dvB-d`'
        b'F-gZ7oLR$WxY<r-s0(<$LC@@!FISj8N*>|c>DZm$Aef(wdNDRG?gSB&c=cuD=;8(<0j>j*1RQP6mJ?`sw(+*HXRs129WZ#Xa'
        b'mWYVC}@G}ZaWn6nG{r?}j_fJF=$&tVuH4x>Z&!Kx*(x~AYQ&3rM`R4@}=m^{h&*Ub3C4D<sWY_LWtRwI}o;+wG2XP~%$KEG_'
        b'kW_))(l|1YdHR+G^g1t2e^5mwPkm7iCzx@IycU;cAvG%{(DD9@nCxyUGL^Z#R+&+^4Y%(WLM%8KBJtom0rld^>(WUG+R%Hu%'
        b'ndFZ-8`^K4}Ppo&C4UOk3W4Ixs?PBQD2z_TnKj~Zl#yep-8<pF8U2H8W?Ft{4i`U{FIyZLiOuPvW{x5OgH;Lluysp3KCqV4('
        b'Z;PgD%6dH4o&eBpZL)CPw9|?rfG54Xh~4JL^oLGvj=O1l8Pp&ESTtn4I*dhyJ1a|AI8>=8<7~3kw!YRcCDl@OyCd+7o$*Q@q'
        b'I-HUa@BRqNJokmjAJ8mS6_YB%c)Off0rXvM@kO8g&KSW!*~H<JxQ+=n1QDtW^}8PE`aTkwz~OV>L`IM~7EWwkfZpxIj8jfV#'
        b'c%(=?xHF&?NU~<Bgfb8c74XP!mMmwmB8)&6xo6k{NoTE-_@)_Jb(7FC3lT=zT>%9#eIf5F+6i6ex%#GEUq;nyU-b9BkyywqO'
        b'Lfg!tNkdVHw>u}kZ3!tqzw+WDP>avrx;PQ~)PLj;t3kp1cV_AGkScV;vl_sl@X=>~1&sGvuXZtwhLX~x6a{LaLVFbZd)dFv$'
        b'0xbg3?Nv2&|hXR4QBbmZ+5Ro+n)V|*B?rDb9d)c>6oNb$ya$8h84~J9My-ug$-{t8E6A-%?ar=99WvDpK=s{*|vH6HYo_>8q'
        b'Hno40?yd!JPqtCK+z;mq3!!y+g^75PvUklm2|z=C`R|<pt<HIsRkH1%7$IR93Sk*L~b*{|7=J*^SAHf!eQaJIy2J%*OL}p1Q'
        b'_>p8cx)!%gtxyJp+1g^(TiZGkB-<aCL7a|Qxacu_q+7pPdhzxqTE@*Q90+R#X;o)^tru&oX%Yjr^_GM;U}8r1Go6^U328RVm'
        b'vf<gF8xvXD|j|PdWHeMLvh9+BAKDLDrvCk$xAs(Lds=4Y{K-}IkFN&)PtX??O&wze0=O-(f&{b_?NK2n{j9%t*ZucRoxls4;'
        b'8iamzJEud3CiCGzv%^?SJEfu)PC#JciMmE^7<RdG;etAZr+;;j;e_m>YxtxP+R~Kl3XCBsqr^X65PqB+AByIL0il{F?g;%)u'
        b'cpa!f@#On6pAD0CHg5<7C=ykwqy=3hPx4+`}_$|OIl<f%uUw&Sidu%oHjqwY9aX9#M)Cb)ZoT_(F%mV+TqK|bP!*u{keJp2)'
        b')fYrABEq*DdYY><|!gmHiAS__>|dVG`7mczfM)L6&{dtNMMAe}`K;nTdU3HI=s$2#7h|V-kiCNTd^!1jR{8tfQ2G=dJT%qXE'
        b'3{AftV94MlFH>W&_uIFEGPT@7}52;8Ll(}YG!dY-=332lSc&WVN4FsM@h*bP%>u1qz{(=b|mr`Wwpk{Y@(5O-p@mzc<vB{UE'
        b'h;@Z{k3;q2&N7ZPc$5HU<i6Iz&c4*vs1aDR<e-R%d(CaSS`Qwp%nCKPSd_k5VFN*}|2SZuru`we)h#j4mEzS<lU(!>W1RzHD'
        b'z<m?uf9@g0Gv^&dG6*Hk?;-pCb~uGV?6U_8t}KT^<`skWA~>$pRM@0KK-i&HK|N=1AeRe1*)!+c?ko0*Tb04sGimSym1pg%9'
        b'<dujeT|}A*)#0Ed)h$d2?0$>nujki0Xn{}YSjXx(I4|YZJ_poY~g#(xu)?sqxw4&Rt=d1tN`F~3cnuN0$N4Gw#)XTTZ^dJ`+'
        b'SNyZa%j|SrGC?JWhB@!sz9i#gS^1qox$z%?HIuPGui`2-)V!tIOgFy{j7~p>l1m%zl6hbIX&*7!c;(xx!l!B4VrerpiKoU-7'
        b'E*Obm3GZtL4ZpwU!e+euMns5QT9dh81tl}MV}9}yx4+OIyMI=FWAyCyF%jd%E6=0eBwQUhzZGpW{8EJczA5f3y#lz}x9R_&V'
        b'RG+1{&T>di&)zK$(T1k}6*FW;?6heEW$jW{J%4rf$g`}`LeBa}<l)iDC8h0~aO3ucy`$s~9&FosO6EG@$xmKINARkRdOG?pX'
        b';MJqMBw@Vlv)mVJ$Za_C`Jg@qs-NF{N0tUgf8J-dD?yf1#<vv|LQV&7eYOR}d$!rDG9XoEW#6Mv^xl55b4-aHjO!O!-J*la*'
        b'z4oN0J$mg5qmA*N8fdN#C&k#KXqziDVP?@nGOy^Ze;cuZVsFbzx~WKlaA7VXV{8t2(ntrnbJ0C2jn=VXrSb65odcBHBy_8pZ'
        b'rb(f#0i)R?w-v=qTH>du~g%y??O0cOy7<%V)%IgUam|#R+-9C;vC-+zK*C==}INluF+HcwZb`9<I8L6n%dDnQ;z5ig~rfA{m'
        b'Npk~gUEL*8s@VwV{DO)#H6k)ilh@$E;3ys#n4NT68{oX#64iaS8$Lpi=G8Hhbdn+ZJ()341gNjktpxShi+3Dc|epSU_=h0^S'
        b'!^~(v&X!mcfr!pvTS5v=FI@A`psvCxpKPuh6JHz<m7xQwpAV9P&efxYgI9qq~?lA&GAN(pi%tt_|jOwD_2cX_rAeYhzwEYQ<'
        b'zeuQY^;;U84qXnbj?8jE-kGw9BeHN)aGvKGWfrJt#jT_wYe#y?`o(k@T=IfQXFzXRq;gCjY9-8M$8X^S$<yJluE;@+qweXxA'
        b'K(!oDQx5q(zNZG!BQ|?m?L{-9;lV@jw>)A(ZBV}j`<+wv>=BP$Uojq*twDr5u84v!wx|!TTI31kSMRJUqT~2u55`6fPyK*b5'
        b'xmH*Sv7vs{|H&XzG?gPr74Rh!(bSzf`X@rkIMsR`F0ih%Yf05}`p}6&qU|RTWxqM6crnf!oQ+iX6~BYez1oc*|(cO2hY5c|9'
        b'cUSH2V)Q+s9<=nyTU=&gSZE_*h`{3wTC4RwD$0t9#l(`$A?(A3Y}_RoQ9>&|!-g0QWR^=FIl?2gXsz6)s($3ElxQXQ&27Jhl'
        b'11KIOls8W2Tm~20D2JuVGqL#C#D3k!^xnc&!PX)F}-zNYZZ+U6Vhs#N8EU$TkhVqSTY83D2T&j^E0*%okRcjgKC`a-aWsGst'
        b'J6s+>V3x9Irg9dIwGp+#6c_JPa_M-=4r*V&trQJ_nnB5+-3+KigTg($uufd#$QwNfGDw-65`fViG|wVl=r*Xd<7dFHeCy^uL'
        b'71Q|{oKJ1qvhg4TX=Bt)1Fse`$@7w&pfUVy&~k^i!0Hn_CnjyF(%}EAGlwjNycj(?OX`Z$z8Tv0E&Dxg)79MS?ovP)OYA@-^'
        b';T|3R>D_x%ZQpcXe!Q-(xC9)RIqDs-pOESspJRDQeS-KIE)|UjEwY&ughG%T^v2C>q(epo0!BjymycD2`wD+1Q*5q+7ZU&L`'
        b'o=b>)07Ybf2YVr)bfBYA=^#!)4tY)PSlJ_n4qJvX{UK*9r2b_Ypt+?_0;;|k%GMqOJ(F*WOiPTmFrt7e$l5yzz=`$6x~CjzJ'
        b'w`#@IW2LU3#GanR7Kuq$d?Ms9pIVt<)F@Nyg4=J_WFq7-EtBpy{Zj>G3gdh%48woFTo7htuTT7B7BkM2jB2Cv;9yf#bfmfUY'
        b'p-|d;Es$bf|IwNHyx9#~i@<c%=4ZOCa5yYb=p6@Xq!u6|1ZrFJ`VWoZWp~MngOq_<Ib8elY0j=-sYlck0I}|H)<1a-6@NxN-'
        b'AEdB@#(CD)abRt8#B;p_c0YmQv%0>?#c;E6RaqZ-Sw7$4xO;@AO`3Rl)iR10S%r`iJS94e*TIruYxh`wRIw&9v!4VciBy|gV'
        b'MLpxrtVw$Uj3%;RCkb{>A+!WaB=)kQQheC^4Lw`bQk&j5cR%X8_xV1eq<o5P!C_CX@ymDtwRc7~sIVx7Dokxip&1&*jq4AHQ'
        b'TL{XNye$!v=c5MZ<QrKJE4^5z}8smF<fJCky%n`l@XRpH!LO~7z9e_;XhANBrk@p*P}=_!e%gEjxK7HGr-XJr_I4WHB7ZA?f'
        b'ItB_C%0eSj?ILT!YA9b<sn-D|>`6X@H4E4X9Zc<ULvijR72Pak(yYoFyr-RPLOHbR$xvpoPzFG0g7`&S{G3p5L__iY5*%*}S'
        b'-ua2wfLs0PXQ_g~w)L}*DGeGYQm5%mh?}3X_!j|L7uvsT5)hr8u_@l;pRb*ESU9Q+qCr4pS!W=HNT=d7qbVF7TvPR!8@vy8G'
        b'|_o*X4!fARV#!zdyTQnRiJ3VpeKuhNQ2TI3re(^Fm@<$!1Vbo<$_cN@D#qF%A~|@M?@6Bow!v3uis(fr?NW^P6P}sHp@J*3{'
        b'4lqgU3Gze4Z$i-@;9YFuA_K4N6e|$wec;Vs4d^c+1&&Dd?1gZJH7^+6EUIazIbkikeRv(Cz)yxPynZ`hEMI*FVQ|oEjatq6O'
        b'oFOvSYfxc}Dg#U?>2$>Z!XANn@&?30cHu2-9t8m34oznyOJsQ1|J^V&x=)_BF56Hxy%#})K|kFUV@5`yo%0U@u$<fP9R-XTb'
        b'Pq_sy&;=hTJ%uu5}Y5!S~%X9o)6T#w}r&Oj1^o*>1oVN`_hUzyEr8IELbB)>(1bOpkx&)43m43~Y>`spVdcmOut;eme)2RSF'
        b'DRYGj)V?iM?X!Wro^cCaJxuId)ccDPsREXT$(JY=mvJ<#><c71>An9vA42`u1p-Kn{e1lINp*J6d$C~0=~`H|R>b>+3D^?r^'
        b'R_U-cAIMb%k`L9lw&<6Nst{rW6SJ7o_|uibQfN(xR+K$$@0))>G_r7kg)BDt`!r+vaU{UAgE?R1Lc!y-YjJE|8J3)q2=lmYe'
        b'>U>H}?HT;lzI`0+%m)bYIhk(#5w;B@?*8w4B|D3ZO>Q8)8rRKxB{c^~VepuaEj;xt0JUDgOs;Bs_N<@X|tLE8zdUVm|{+6Ux'
        b'JtjKT41ywP6CIXS^mIi_%kV$(_b>jz(wncuaCQb}<idRG1%)gQV!wJmNjC^ek>>BKo_RsXZ5N|*sb>D@;TGl1j0tx6&REiL!'
        b'2dHX}6_Tz0_hB!V<`@M7%ZH^Q#UnXFcv=~8Xz5EGv>aNa!sdFZH<X^lXDNSVuZDZ9-0+<n8XMagz7I}H+<VF%Eq=VQ`@sdJM'
        b'cPo$0_0zTVf$2UuQs+Qrl`TwHmkfD)0!fpu$JtC6Ui+IiO8iGCp|<v8Ot}{XeLr{LH$vowwc={T91n|A%fGci6EYe_EGWTU`'
        b'Bn6k7dJKt=865$Cos~RbN^R+`rLqJ53U$BS<YE%*mS;QQ=jwAf8MCAai3geHFwpU{ZsRZ{@e=x_sM@N{LgT7UqQW}0yG{N`Z'
        b'=ovu&VI17dMQoZx`Me0Ecb0Z+wyjdA1C{z`qc>z`>B9LCrDu-F`Y?c6il73VdcfmNZAL0*=z~Z<gmFdFH$&ry2x3tlh27fWh'
        b'^rx)~xkTodM(QcjRrr}lL^L;Z49&8<t|FgNdt8x$t{o-5-HSp)L(9ABPeK!*%nVuv3jyxrf*w-~3FZyyekB_MxWve_{j`9=J'
        b'`j16Q6FS(${4ugb`stXB~<0F5a^dUQRd7TnMzztHO=?OHy{j`{p^Z_@H*$QhzQp#};Lk5nRdxrddLkGQTkzY<sXy?&dm?!{z'
        b'L$%Yt`Ovp~ZF>tRrCK{Kwa#Op-l=oDEq?Rh>`@c(J@EwA==)nQlp>&LYod1~0kwf1A6|1oWQl))emvv`YZg70z}Z*sm9J?uh'
        b'_5@e@L>`v$@2Z3*GdD2af9Goc5wOY5u;B79^V#S8}_*kiLXrXW)s1j`n?PMQfMHboo=ns4%z#Ng3Fu`t450CbAoqX`M?qxuu'
        b'AC|+ed?3esd$5>fBByHro}d+b|&KOO<iaYHX9PQ$2f+0Gkb;K2dz%w$?l44Gk3i+r`U7p+FaR&0~P<X3-mtJP^|tDZeNbeD9'
        b't-#UO$0(viAX^TGRxi0?bmx!4hNajTtA+35*-tk8omUjyxxJi+X_Y*R6T`MsNJ+&EeBtymzo6Xc5x)E)GIZE!`%jdGaI2|6B'
        b'UjUy7ozOB@3{?`(_?nfOrRHe;DUHI+YXX^yO=1jY#=TeC9IPm!t9TYoL*WKZU4IV`WpASOyOYbkQ5So394nKbZXHD1n8FN9='
        b'@IAeADbSntvN>P}7XQkkEfptFpnAXL6ek0?{?5ix458w9y54056i4ue21<a(fc?ivHyBV9$?4#O3a&+}v>C|A?OEO`gaS|8o'
        b'mqz7U1ALz1pkpyQ*qj~>4!OyFvs-%m*SBYCrWPdK(B=MHBTxO7-HoI@!ykrPJg2sUBIjS_u)f)B-^7k&tHO5_M#*Y8Wg3977'
        b'hx5ljqeEWd}?iyBB9@#DMr~N2FItLE=SPwJH;9xYvdz#n7Pgan#gG9=M||BOfos!nyk2t0_=;Je4xQpgb61xk=`qg0b0kv&7'
        b'qgG1o%2=`Lxphfp8kHm{XH-+qRaRU9Q)4Y)=&+#o=9^vv!9wjirkP`F&4>Z;+%q9YJD@bHYuz}z?}bZXw?m$@{keImPJpESA'
        b'&|L_saqT{62QtQ_zY0zf5wMI&3&bH06kiDx3qeWVYN(V}_ENiUUF9k*pijXM%pU03bU2O4MKazBe)V90^cQiM}9iX%>TYA*h'
        b'6bNYf{sK8*@Z?xRn=AyZ$YS20&FP{4T`9C&=~4e^3>76hYom6M;X&f9R*;wxX7Mr=RpuRN{y+s;3~kx3TmafnK^vn%vg~xKb'
        b'_#a9O*>G=OOPQCx60guFP}tJi{`=X_QtVA;o!042Q%B^pJ)FYuk6P)txhKP39i`Jz&?j|pi;F@dj<dh|Lm`wEhXO=bF@E6M}'
        b'Yp?fz&hn-WZ47{2PM1T<BmE|6Fl^0?)4et2S#0s8sUZaMTEr&WD(|GJx-yIzL4o6F00`Ztz!>65t0`D((EwssHviz`xD*uqg'
        b'qt$6qg6$*Sr{e^y+8Xp{V>xBfycuj%NI1^;3;)TEaGwHD?~xce#(Goh&GVJF4G+b+f^UJ-!Yc8g2d|971q>z|HOTH|gmTb}@'
        b'Meb{iDq8t<3&u?W%81zs$>3;=+#BYr)CZWtJ#$rzt{#ZJ5V}dC_iSTK2KN`vke5Z|?AapEn*wS|7-wbX>1Q%_m!3<+X!8ikG'
        b'UZ*w70W7i>Z>Rz|`$tJWgMl3TMGyZxO{bW!o&Pr}Xxcq>FbP1%<_&MW_#Ejt+wi(fub7fGJ0z}(+d|FVV{6uPf!J%A%`J4Oi'
        b'OhHO{0NoweotRs@V$Iu=Oqr%+RFaf6LG@IH$7dJ35Uy%yigt>Yrn}ITn{a-*WSO<g?ca7I<w1I?8ql4Vok@16P)5~qLe1M<`'
        b'*%}_y1CO79$+uNc9gAgMP2b*}V5Kk;&`d%k@u9q#iIIb0INuImgfUDm3WGJkt=u2SzU@Z$C(eut#5dFPlN7MN+8~?|<L8%vt'
        b'^$w6A+;yAV6{v6~7;md=e?oO-@@8~Kl%*T4ANtt#+uP@XrXnllVATbEhj!#+m~pWor{wsnD-VEYLhcD!@`Sm;Mp0@(Q2>-Nl'
        b't>|+pkngJG)YhLIGKu*(l-TcK+dV!}!n1mi?j(YfUYI;tA(jp-JZt<;&Euhiy_H(EfL@c|1!q^HpekD1yg+pL|&LP18;M#IV'
        b'_L2M?K~JohYF$1Fqk7xl?687?9XY!xLD*=Y((rw*RFYCRckFcnS;?+jOQ|~i(!}|Q7RYLk<q!lK(0l5xQPCnlJfxB+`)`H+)'
        b'mRSirU4%Y`i=A`JmjU2DY5KPz#-Vyqw}&+@Sk)3Kfex}g-2B=%>y@=3#w~7kuRYuR@iU>)&2<C8^(cpoFhG=k_=F*o4LK!2n'
        b'X-g%{&lgVsN4K9@RgHd}*&r$2qAXYc532oK|I-XKYDj$8E#Iw;oZVdu3g0wuHPOSes|Hbhble`g5;&X)qCUYAc^I%x>AS;G8'
        b'B*PIFapY{1B)i!Lpu;IY58B>3$*64J~&mkgMJ))vC4;|X@Pjx$YJe~kKCHA8m~Xeo1#*|%W*Y|G9vAp-haH=oZK!>lFDj1E^'
        b'O(m2G#yOu4)4u3qs;X?ys8&Q+pe%N5dtsz{`z-C59q$QJyLD$nq*FGmuBT1oA!=4M(u6Cv0krPDSWnmvTi<0<3itUg92c<mQ'
        b'*`+t~L7(r^osAVZBgG^3V4Q}`z;nfpgSW8hNql#aD5WU#Ca2#h<Epczvd;0QK*nDfdLw~a?<LEcp2(upm1TBLC9*6l$47x(P'
        b')u$g6u*t7Ld{=6p1?TUYwI@nEP+oNljkkv@r!qu-?j7ruzC00U2+8yb#cw^T{Mtd;QPU42RgW!?QGdW5v$N4fn5ja_*P)Uy!'
        b'9dS$V~C@nc^gnJy6EPU2rKLmQ=WDtwzVOIPLo>%B+(u+tp92V@J$Y=~JGpGchf`n&SPewx<1;3tCsTY3^4wgZs2FdzY8!HQv'
        b'3~yI&adNg=zTNe-+r@btgdPs56$mpM}B0VE5BmD3f`t)6~)-(P7oH@=hb-jW6(jW)6+tuS~uF{LL5eLmk7Zee{3l+dJ-^p_H'
        b'd3ZE`3is5RfgGSELfalJvsXb-Of$OH(b*_A&$gbHW&r=5m>sa8!l)V%PsGo}o2!W!5r=stT;g<Y^L2XLH;P*0Qjk*q&-MO)O'
        b'8NVL7yniDR`brQeV?TTglx^m1Z&m=mkFMi@5{}a>PZmjVzHt@>H~xeqrA$2g>hRVNBOd56J^cKe784aWD0MO4x}fj#^&a+3G'
        b'^&r-%IG*8O;Ih<)MlN$2=071g7`3Zw`8Ka2o<8*uD1(m5SyV<Gf$p5ma^o}PkczD_`<7^B5QUWT6azUQYjr*F>W0yai+2Qxj'
        b'1|G3dFOC%)VZPKjwXlc`imrjev3S*BK<9c=NGLx?2GBrPn9)o8kByPGgr7beOjEo2r`+m5r|yb&WB8D&ncwJ#K33j~RWs6xq'
        b'MMUdC=8_78qH67Xgq^W}22qeh%~_`6BC0zp7vcBjVec@QlbA^hMgL`HCLoi4zk-PY}$zT7w)c)eBE*#pg1ol+k!5dmB8+fs|'
        b'N{(A~kuDy+{;zS<T4`CW>rZDtWONF!#9U~)FRQ8mLV9~i1?6K^kkSKS?jBy@q`8rQ;-#|yD+nJ7qH3F;`$)kNus;ofg`KhA='
        b'p$Wm|j@~S5ZG~3^n$(E6Uhd~c6}G?9PxwQrF<aAaWKhkD=SxCSV<1Sjx`rDSAKkv%#jE=-M0F3G`L%44h9i^T-(C2|h4=q7y'
        b'GTncU|vz>a?KTdLg0o)8&%R$cqzlLG42S!+|Fn2CyXOk1Cwu3-pSX#@ia!01H3IZ(<#Pzr%0@#Wr%^6ympPpuP<kHvolcAn)'
        b'MGy?oJP0p+cNrM&vx}Cvq)4+V!S5ac0pPhd=_a6#Y3R^pwU7$vI|fBT1z#?%Uz^w}ytHc{jgngwVi|spkbeaM);>*zFxSA+P'
        b'NIX%T^6i+0IH57SxaJD#>2XPy2i+>=Ex(Mmkz<=(S29Lg!;(9Nc??q93DL879i!`)w0*^=};Qn85#8cek&KRMv6V{*w29gex'
        b'DAWaE>#Vo-zr6+y6L`c+KqEH*8{y&{}D!=4G&-ouebuQ+{xD6cIOLT&O`E;A#4_?;CV}0A{l=VT)AH_hs>c^!QhCjm2Se9!R'
        b'U`0REiQDxa>lBB|kROwEB;$NrnIwqpOW7GUi~@1`dBLtiz~x}OekCt%3`X(e0$j}dr6!@Xn`y-VYhLup${Bea)i%YCD`CCr('
        b'OpMHE~CeVoEyLWDQ32L^q$&r2~bo>ZJaV^nFZNRgu)$KR&z!p^M@0=n{OdM>!iu!tX=vltj}eZzTrWy{LhD#YUQxX)UMCwD;'
        b'>8K+|=n^!h*2L)(w|?Sx_couVl>vq4=;EWlGo9o)A=nZ#P`_+SlO~i@i?@j0nuzwYDT_7%)C|xSwuMrywld<(;t>tCu||13X'
        b'~%_JW}kL3ox&FWX(Z2KzHBpI>=EC98Vf@zvJ|JmH_Ywn~(aSt2EI0fIDY6Fr|U6=Oi;Jtb2f0gTN){V4c0AEs8`V`pj;7<<X'
        b'ENF#tiGdI$v>4Oly=NK1{%OhZMg{HBL0eY;T^^fKySrx{4-Xn_cwyxgv-TZ$*&_zLvK&rF|f4IK`f6JCPJD#L!^_GiK?%PGt'
        b'``99;!xLqQC_E??e3DgQt~RdLrOY<hI_i?(<ge0at${g0ORU76F|j@3hv@I6)|jJY{6E)OO}Wlbt$;GS7^WG*8vP=tV7ohHb'
        b'8He$H)oZYz<VPko;x@x`un*6ByCs#5{Bqi=+&Y9fd)3*WL}silS=ShWqxXjRvhdduMKD@eOqib<Pezq&C%tpB8fwbKTW`(2H'
        b'Gxu7bEwM2CE}31IImdv<TU$n@NL!W6Qb&wxibenkw5v1Xgb4;jfM5#I!r`=1c;C8@;|qIS3Q5ytnhv3NduJ6rd0pOT(y$6v4'
        b'Y%T#$s<p7>cqe)@EmsSnQb^rcee9iQ_bRs3*V8E^g_Jn;K19eFNTtY7U-Mbc2A*Ln{otUg8iM6QGILm^g1B$ejGss-ExOup0'
        b'i+pw5PW&3o5a5)Vd)}Ij4rC3Gli{i|Ue%Q=bd}R6pCv4A*wDY+HHC7f6^?Be+SV8x;F_h#|cqx>|I#SjW^l^nH$_bpi`evXL'
        b'6TVL;c1+Vyz_0s+<r0p6B?gU~J|FFtAaIC#y2O8!gJo#6SJDd=`SmlU9Z5WP{awn6EC2>G@Z$zA7^!qpB)MVy@HLT;L9Bo)!'
        b'W(U=(cmkG?>SZtI68Gem1^##JL)6J)%khWn}(0XhcfED2yEIUd3skoV7k&*jdPQ9@_FcyRcAn^puRCmo~j!UJNf8zs$IBr-!'
        b'B5Cw#)zcq|L;Mlf*&w<9yh3w_NM+9>i0%?dJPWEI>uv^PsN{5w}}bDFzB+DA(umL;CXg!$SYO+K?bT=Mwa@v&30}qUYnsSz~'
        b'H@-ys3E8rkoOvBa|1`vff-S-+)cHu$%xu?ow9W;GL5ir0#ayP}?q>b|;f92ju-Eq{D99mQYk@`ve3k+!^|U4Y`3Xfawx+5cI'
        b'u)40gA2qjt8)jm!!SQA-y(khAuz3JC0i@3lp-0Z_HQ@mNY0ZQi6a3CPX`*sEg-rUA7zTgzAs6EaQpIpFXSvOm`6Bv=@7=P!9'
        b'AZqxh?5?cSMy&`_$u46dtgYsYkC_&NeW5p<`(DASMN#7wo55-%Uqi|Ud)QqzEgKZaK=`U8^<Xt-KCL>!H=i4Vp5za|=A>$n$'
        b'R8M^D1dP4u8*6kq*xVjeepvQyGP!<k5HlEot?kz3-<)#Sr>ud->LG^r`Nl+YZkQ*?djSn&CfFL|6MPH4Yvk$EDec&45YtRIW'
        b')P1hLdG$tb!{@G<dmC@Oe5923$M7M4r+Ib$L$?O!N`p{c-O_4+U0Y*WKAKIY&TH;9!~NSv6L9+5B7K0RqqO2wcelV~gBYIPb'
        b'v00g)#>X{x|}_T5Qs7HhHh_58&$zUZ%BCJZ?$ukMypp~$gT_U{aS^UpY7y`8{>mE*y;21+nC<oHsPHo(aX^std&l7;`$K7&h'
        b'GZDjEEBfxh0&}aEKtP`X`90w?h`u6$n3yGjtT#A1$Q|zGCtlyjm99u(pcO1b!L*G?3whXEU#~pA!OR&hp&BRVlSQULMvnLA='
        b'@(?GcN@=*h>GIpROmfbeYPpN#IC+q!=eos>;Kp^XzdATYDfBllQwX?5QPUkK+Zvr<-adAn>M(51h#I)MpMknZ2Ih-UeEz>dP'
        b';Y<u3Wab@syggDkR46nO?$3$4yi_H)H-oZjgt<y)V$Qly?BYd)-`>D1F6LBj4w06wjxVu{woL~<f*L>>~Y-07CliMtv>Q)Ig'
        b'W|4(!5!(Y#l}#X+|Vmkf5jpcin`b2qq0F1eFH>3~K+7H~WEcF+{EHHv$sK?I*OI!8U5Z?cq{5zUlaFj$pKP6bkXo2W*f2t7='
        b'd!gx-E<k6sdCVutmCn5f&L*tq6UT{H(LG%eYfF8&phoOa(_q|d-%rTnVD;qtIyOQ=t2JzlO>s5$nOfs<Jmch4>ZbSt)Y)Hu%'
        b'$x@y{QE)-zcmGUKj6cFp9li6=qxWVk2)t8cnP`9w@$xwv?x_SEMum>4qLhfzzxbGquHx=>TnVn9_N!cU93+T`llGQ&h3N_+V'
        b'm7k-L-E&ombr69Z21Un)E#x5QJ~2QlpyKP%r5o}QUkgT+H&ArW=Dg+*m$@LeVM{)5DFL&^UmR?+F|0jjZ>~SZk3{Hud)-BGw'
        b'mPz+HG=^yv3Kc`>mlVt^kwmvD9IW1N!EdKSySF@nclxuYYglNzRSA^o8C_Q7zhbsScHz|pYBLl|KVNG?k#w#M(|MJ1p?gc4;'
        b'?A2hKXk-hi}Tk;OyPTncLKd61gE%Ht~F$;CNVy*cLN38@-c6sS3%x4|D{9?)BP8;1b9$KJw}PI9_*oGkLz96BE~Zoa0_bVAm'
        b'mI)gK?YP|#r9UBAW!bk4?C8qCLI9-(*Hkq!;TcZ-`tQ1_VE^u0(X&KRC{ANNv6m+1>}eX9si<Gm@a^#o)6#p^lPNz~iOI~lQ'
        b'^0I`E|8E@V3Y)h3=yqg$~66X#{Oz~mRMp}fp865}AFMN4+)DXp9_pZ5E$3XeXit@*YS>K3+U7Au7$2;%8hgFLZ@U$>+AAL8L'
        b'eGvHBe2b2Wrssp~LJ1WAv?5|&w=jk#DAl+7i{fzd^#;)p0(Uvo7lcv!_un-vzwPPta~Voc&yR9+B5+{ZKjDj~1g;#3lD^zRN'
        b'7(oFQ(})cddUlDADE(mD15vsY$K&KuV1~D{gg!M@rP!bs|hSgyFBoYuMYKegG&}#BRcliOWqo*g>s?l`t&}KpWYjvEQ~hOA9'
        b'=4S&BLjC-_|bUpNB%idS7B58)Lr0E}6f4vY@z%e4@97^vGNse+Iste?02qhJn+O^uQWGHU;{oRofVI*HAF<`Mm6Qn9Wxo`{0'
        b'H7s?Mi|3J6SfOsrItqk~r7vEL^*W5lyTPtgfF1{m48HXabci&fRlKd9--j$W1IMH<@lW^BBpMPQNWrG-E3NbKFHt5{vkiG9}'
        b'(stOO&FwaF?_v9=un)<|=%Lg(roBx$x$Td3Eu4!kdv`^8&^F4Qr7hz=Z=*&t{8uT}<ca@0(p+WP~Vm{=k3qP5hL`RYJA>ZPu'
        b';QMmd%#BI$q_SZ%ZB9Y#I4&H2xQT%tvJY~Nb`!9&!La|BFARNUqpuW3$)r8u7h)vvW@q%ZyQ>+vTguC)cs(5*>LUfxZ!qw%%'
        b'^k^X28kQ8OUr!n7#JFr9Ap^Ih0QLZavWDB;Ya-Y0%bAe3H-+IHN?c!zeg_wFBOE06Yq-KKcKj4hhDim9oIdsJ~^O5NAFI>vP'
        b'^d&%s)9B!HlP)*w(J{$TAvwkF0VL^<!Y|SJ&~fLTdEZfHNhz)+n-LVCip)YvgXeyCWfpor+3#VV`Iolsw%g-^)+UB5vGeppk'
        b'|X&ZlQI#sDWiStee~eSy27pSRJ7fB@Z!jk(`oVB+Sc5XL`ihP1G@!7@62Y27AquA2@W*Ume-FGdZY&K|{k1nPGj-csc%0>hK'
        b'uIh20B&k=un>NNqzWjD3-B!I2?zA3vqR2Z0CCM0p<^xlud>AuLQbTOrC5NNdR@SC5aJeaXyq@DLNfg{SYbj1X27#xY)P^Sda'
        b'mbnbmMWEALE<9_8LJLHlZ#*ZVyG;7biy)}#Ir#WaAtv3pf8F`IBWBZHvu9ry#<)kXj=p|RL-Aw<-IbLB*c;f8;+Z}Vf_nQ=l'
        b'Lrkf$7v5!nGlp)Ftk<@GX$SK{1!o=F+J#E=LBGq|B2J_N4fD+L2M!XR)r%UzTUIHgk}!=76sagftB(#^H-Pgs+Lu{$_mQQE3'
        b'>3FvC|=AeR07ucg$Rrt+c6f9@LMez5SqunxgSP60ehx^=rwqL?MW4%H)aDMa6{gWy^(VkX=5#P~R91JFYwMFbH$T_G<j065m'
        b'_?B4gqZHZ|{-d2&Py4?ntlZCMf*UW`o;@sX#aS8AN+{vm!?UMi_mx)y8meP={@Iasy$P8zjSrhT6j26PF$-aFm!o68VI21Dy'
        b'hUo1rFcc^tslt4f2{{^scsis4%l4~GAdEn-0I^<XEyc}AK^_$KI`cTS%W_zPyy3Yr*%Ldo4t)gN%bkmyI0Rd9F%v^RCY7KQ&'
        b'J@qFboZj_)ixfngu0QuU17pkE4-e1MA@9{D>wra2arH^3FDEW93{#E2OGBlop_@6E7})R06wDE&Vah14*MV+rtn#&p`&vz68'
        b'rN{xN-q*BK0CTzx5owt!P+D1IH>^qYtVfRA!qRi5m~`G=)>+6i=VC8%Y>?ZFCw%OaYIXKx!XAlEcFdzGxQ_S_giM)Tf;@nc7'
        b'A`qb}4F?Hpez)9g5(<9$kSvH!8?(T!PaAZ#gipSwhj^yCgd0TJ7z7XMypN-JMPI+fi-ulM{zEfmy*<L$`PmaN5|`A^RmxTfV'
        b'vw+Czt)gxcocT3Da8F1b#WiEdRRcX+M2kf(U2<LD+D#+jO#`>my6_cN_#qfiFYrp!c{2dUD|)q8wmC4tNx5;_7DF`e79e#_t'
        b'_gJA+4@ms+42VxkjC%@)pJ`JTxPu)4_&Vz4%>>hpTLx<#;+GAc42nokRm{pRXl)Lcf?=`UQQGUc1K2%g~bWQUERI2~}^x`=o'
        b'JoijC&7ndL+xIL!+UQKfkw=A6@n1<C2s11FIz#!0-M;m!5FO*9mcE@fAs}=yh?y8*rGfR0=%cF0x9`OA)w7x~yRafqpcS1SJ'
        b'&U$WqCuaaW25#e?0Gok+{8~}ezN_K%0&bgoLU>=d{YuvY2H}>)`yPcTRYU}^>aW*s#m=LFE+|`jIi4vE@@MexiCP10X;*&c?'
        b'AOtPE2WOlyKqGYfS~t9vV<(l=l1Synman(yJDjUx)4YW?j`MC}ml2D=mE|0qbz~aqJ2tv(z`Pq$2B%Kj)FnR5WJkCIp$SN4J'
        b'eF>z(#<W5SMOqsYG)d!~!7Z&jxQ+l=g*BYPmSKdRfz9q&vqZf`nGxjaDW)V*k7w4Qe__mc~a$tLx;_H_o0(v17!ZRL~M(bg&'
        b'N{9<l)uzP8*E@Sa;%Vzn9AMF|<Q6o@kFk?O)ONVRre;X3O<?9J%zYGohhFuNz6415cuE}E|lpT|M`l$&p)$>}=Ax}Eqglb)S'
        b'B%(+fBl$xLZH_uX+*6-pcaOk=<F3lm>mcw$Q+J{(`uW%^rX)y!1^d)$Wnui)?#2_fgF&T$e8@9TZO|R1#K<Si()nO`T80a2P'
        b'wOrFQ$$tj$Dc<H6iMXz%fai&lz^GQFWe`zQ4iS~89hLX)4whn!?JM6p6qNA`yacCay~)ksXd90g8iuc>QdYH)3{a+la`2|la'
        b'gk~_V5t173Oqouip%{cE&imabD}{0bUR*>O&6?XpnQ-FPZ@=IS&NV*fG3%-c;B&ItqICdIx<aP>=6#i#{;XsxYJ2VvL4W#$t'
        b'9Zw`i#QD*P=ykAVME$(Kh{^}cVn&+y!jW5|?{IaA1#u_Pgxl28;$ijYv5Lgs`fRFX;}5-OEMijstcLJ5gdWQs_r^zPI57oXq'
        b'yyx(`N_pj%ib<T6|y|3%J?(4cwRt3vb7VU0^2vhsDRdE#LNb!t)!VPh%`vg90WQFOr1vL+~$ZwZOTVB?of?;rswGkQps*<-#'
        b'4xc9AM(2VnuQpRr_Y%%LEq@e!w@Ons;_q&xW7Te~EeReY+NOb)bd(+~>o-&h8L=-^-Wsn4JuXpOla^&rUs6+KBZ-jSPL`ARz'
        b'd-BvZ7Xvz0ZBn#dvEEJ)0tD^Mw=A~CM%n!h6EXCeByen(+EV#vLCU?Vt~=(U`^3V6=al(ztwPpQ0{h#VO<LHSP@mxCIEO7U8'
        b'^yg%p8oh>EA*L=rDX_G^j`h-ImwihK9_*|Mgwpp)67pO*<BCd<b-#&$m^>p)14nqVpbJ+*;nn8Lvz#tT}8*`(hgbYSYm!-gl'
        b'|!_~Is;DN}GxoNvy^MTl~}dtQ+sd_s1vU3;lWHSmG3Eh~yqFSE~Egi>O%axE-@P1EyhO&$fdxM|8SvM12xiU``8gE-LPi;li'
        b'E`9AW2z`c%_=+*h}LGHUyOv}rX_LtDS)1LS74+`Y)_3nO54)DqCsiWe20??VzJD$NNfcT%W-5#ny9>>(nij$#d^^a%Eb@(8('
        b'C#_+J6dT-*y!a3+GXHGyKV-6ntX&!<MuWmiAD2SXbL0MJl$kcZ*|2p#(sd8`<n0K`8T>rT+ytt0tT9~6g;YC@Qp8<h+GFscW'
        b'f%e>yDdlM<rGlkI^Nu8EU1`$B3@!6#Lx;aRs7;W)93gvW_HaQMdZg&QJpOWGUojC)=U7-FMO?#|A2y`_eXoa;Ref$n6^8X1U'
        b'-31ZJG+&C4)U0eG4I3)ZkiS20N18ZDDjq0#aYhbG<3J0A1EAHQH^BIEO`QRj(mEm+*i?3e0oHR4(0hziKkz>+|z6j5U@~f!n'
        b'3IY$k#gD%o;ey31%NEHyeuRs){<9O>gW)I?P~PhY)agzT$nYZ_O;Lk-RGg3AQjJfTlK;Xv1T<7lDxAm^}#o*b#7mvr4wqKkr'
        b'tce*=nMiBXV0UsJ`f|R<6b5_Ib%=h}KAKjr4zf;YS0VF!oG}A8(!-wfLQLp%*DQAbElOYZADFI;{6=`VL*yy$z6?&4+CB7%K'
        b'X<dCTugSVah=bxd9J36iF1>#$G6AsAd{>p_6bNY%?%lJW?B?C+u3laWv-6(5+sgf=HxXncpXMv&VZeQA^7|ki4%C(R_L;a2J'
        b'k+$Uvr51)er|O@@FNUz$rcyaF{q&0G*g+EKn`sUnFeRh5Mb&k|Awnk5X5}nY-)Te1<h&W)1Pw@SR6Z@qi}-)3ekp6C5ohD*_'
        b'TIM9H66l;#MaXE+l!EtPI})&;5^8+H`Y)!)6(^z$Pjjd@@s0#YIQWHJ;s0<*1-&g#AK2lug}SI$T5nv%}eiYtq@lu(nsIoiz'
        b'SiueWY1eZ=g%64s-xbVxlLDP3ewL%!!niDCi<HLO33xsjRh@W!jA2Pq`Ye{wL=ZaZ$~BMqx>R>eGiLxa?7#o9jwn13yB$fH+'
        b'~4ucYe=@jW}FF7521Dd&zIsY$~sUtwtdGne7rb7tJx{c9a5q%qNtJfe*`Uz~aTF5{WM)!70#X!oZi-z*e1f*G9rrQWJ;MJXv'
        b'4vBS(AtdR=^u+_jY(H$h=;@d?$p)zC;fs|;Y>20`rBZ7l990X{<G+MpzT?^}a@wM(l4ZQhTn|;R^QJenqqcdwOp>o7uTMXw^'
        b'yT0cyN>jmi!5+NZ*0Stz3eF8fxo?70(^un+~)nn1K%~*{aP!{1{0yDzrQ78s#BYP=l})||2v1nd03%-PvY<7T?7QDAFe<7i-'
        b'GDoj-Ga3j)o^rj;xSD6>nF6852WSwtP0oya}5g^pp$-u%euPe&GP)zi6Y}&wB(7AAo`QR(=I-1gS|1Ni9neR4|B>r9k{e8wL'
        b'$|#2($?gkyAH+_aN{EQ;gUsB<ID%ap2#Nj6UO;o_z8!vGVPOtkO^9jG4VXe%#ADC5qOQ0@>=ZQnSfr9?o?&NBx>NVmz?4Lq?'
        b'&3o_Q&bK4}*(5oROqf`Pq&#^S*WfCx~5xH>kn<50<UaQW&frUJ?ib`(}5NKjdH*dQXTn}<?%M-AL8M*q%V>%S{(!c-UQ##z~'
        b'`|*uiH3oc^*WGbmxEB~txE}3P2B@OdSkV>9S)PblQ{{%dQ<cuc8VEXT*;c1dK`|L_-gkMy^?F&A-YprpS4ms?c^!e&%ytImB'
        b'V^;@`P5|(C@{EokKLyt?vF+y^2HE+Kxoi`PYzjay0?v86nNi`={U=vS;RPIk~4~SQ^Bq)vCN{61!(?K92Hi4V5#B8@n)0-?K'
        b'{12(=$<YtL~O5dn|~w|G2r~6&)gv$JnT_Q(@q0`#V@g1<`$Si+;SMK$qEqsCzr9e*s4h2KTP-*aS&C-_0+2LxFi~Cw=B6Q@}'
        b'rtKTV5Q5Pp@mKOsyA(Auydv7JkNmhIs+YdZ`DAoAy>g~NFiBux}+xV;C8gm%?_E?y+CtF+pf1vD={bvS6rfYwLc_jaA9BQeb'
        b'b(g9u|t>)fpqN6-(AUwAg)}GBI(5XU}UwR%;73$@1xQ&5Orbj_l2TGWZ>ADdBqfc!bjo0&oYtuKERWIacH&4r`581d-Ven#b'
        b'u8W8UGV}=fvRECB3p5<G8UnY6yl<D)Q&75SdGEImC{i>q<gyE-wzq_x%nd{OZpY_otOh48-oD|_3eeRYe$>&y272;4pHzG%r'
        b'`TTCYJt}T2#&V#Jj+I~W#hfm)2VcbsZO}F=n5;^xuQ_v+G?=4K_9r5M^0g{9&|R$&>^?;l3sl=2Rw{;+5cT{KTHa;3#!Lc0J'
        b'}e4u`GTW+~0hzS&9{)t1;vAvt|lZ%U+yL{y8@}$capx4@^g}r&f-xTZ{o6wp4t(npDt#K1Y3T!{)PX0}<zSc9Go(h8LC3E44'
        b'!?aAmI9(mJ$O`D?LwD5_{Fw>6v(*i@fkmqPqa-?O1~+iTzWJ$7*FOJ~;G*ED2ZDP(fP1B`EM5!z$a435<IH`6YO!|;~P^9mn'
        b'RV7jYB&$fyi#T4sZeyR@HO+}quD=3hbb7IHaRDSZH{-=1@!50Gq-ZV(+`)(p3PlfCwW@n7g(Pu9{Ua1r5S4Kgh+k@^tIF2f~'
        b'M@C;QpM7kdj;G6>t`vk7@s6QpzPz))h~_K(-ZLePiU(+X$D84hq4voz4FY}2(y8?u1&NB5_&b6G99hm6`O}#KKaP6elv>UJS'
        b'Bc&Mv*)bflNQgxuR;gG^tBcZ=Gv$vF~c|25?M86@7<v>cWJ$i@q14oxS5jwQKXZKCg|gXE$=|1if2Om7dt9`Z9d=<h+MlXS{'
        b'tK)^ZG?4HwVh>Q@bf0_!%rG2$~JUuYIxvk?#(#*!FDXw&T%W9xEtRH@=?WLZCvujoJYlkn>9xPu07ib>mW)5-HBL=cdy9ZK$'
        b'x#OTpkn3;`7nqlAOf2nh5Jzv`(=L#F#iyJV?IGVZi*3Ik<wS$-W8gH-qXE>7h9nsu9d{|p~!sd^K|ixGI7pb};=Xcle$SgZD'
        b'<+5||sN3N84K=~WXW*=Jk)O$zS4-7O~*Z%ca5pv246uo>Dk{MkI$KTOFDBEUyaRdWewiF8bJ5nLN+xQWo%K*vG_banX2snT0'
        b'oOr4t3%GIU-=4Qw074zRrM2uSkWH11;0>iiM{D)cZw?HIx602v+c|gj;se^RbLt3?Jo8jGF@la<D7M4>)$lXx_1Po~avbD)@'
        b'WwuX0vSFF-DTndJrsEm$3vh8+us+YM8JbfOLSDI1bA%P`t7|rfsR)+h7azB@D7#Q;|A1!9rCST5_g?n3@$;nyO!`cz=XF@+m'
        b'?QNG+6z4Sxq8%m{8d&&r;xP?X|0SoN3_tEcLhrg`Azc69YzM5o|h_>sY!<1*Or#^Az~u*OJIBI}in~>kF^Db%U5)V=wex6t('
        b'f3oo_o=@8Mm|4xc0^UUw95!n~XVzp}{&`LXxp`dogH&OEBI=Q=sbDX@7wupwrn%E$tF8~Jmx$eH&1q&y9JSl{+kvQgpFj@w!'
        b'1$9bUMN84acCLfyl`QTJd6^!JBF57-}Ht3)jPR+3$G|0F(-}I#oKhp0*`vP1+bvy6cRoYavFLmVc`g-V=w%=E3Mgg0>Z2~@R'
        b'9MC*TO^WxVfNpk2`Tg6Re;X>YykL>g_zLzlvDoWslL7kjjUopx1ZVGw+zn=7Lm?kb2`53AsppA^u&1K;nTDC<b0{<w{BB-Mg'
        b'U6Qzz7B;tL0|BJ)89oo;ONq_=l+cZs&a}q*1Zf^xRHI#jvqv;Y&o-1D3H{Vo3_7R5GcxSNTZYs0t&9hX!#Lvh2zxLh%RmjwN'
        b'*9Ve~BBa>K+xX_r42;VT0%H`Cugb{*{kS4?5~7pcaQfU(Zz}K~Rx=o35qD^v(ZZO8O@kg-o^@;*-wClT_4SY&+)5j{IFK9;y'
        b'EEzdxV$nW$&C*Z>;5(0cWiGsvg99Q(MQ?5g#zHAD0X;4s^CtRO`J89M#!<~R&A2Sq30Np%>0s{Y{WQ3iBz7v0!xj)3P=XK?4'
        b'Og%ICV9{Fg36EeD*%a2G>X9FJP*UE^=4OHOEZHv_Jr6D24rG+n6%$nHC<U{q(2?mnoE?eTd4Siax{>+9Q4V7%QQ+<irj;$0s'
        b'^%gvqOQwf?p@GAOsTw3po88-6J|e5IlEATSH%=AuWl)$e)ND3KVaUIxP+sJ(i+?`WF>bm$pMvAqlyr|VBI&rIkliVb?HLX1!'
        b'hPyi)Cxg5JJ02z)JEuQS);J*qc|9a<VkMLCl5t}vT<?6Vsf2#W5Ki>R#~*U?(*p;1nk*g#agqU)OA9ar=NlW><TlfDcG6<ff'
        b'JRnmk$Nt*zb~x5|&!z316T0ROzujbL|t+W&<1Xy^H*+jB)Orqc%TpWU^qB7}qx!+J*_>^*>+pjL5*zGa3SKx+VySw%FJt5%n'
        b'5^vhsGWSSCxB7-*LnR)TD{P*{DSn0bw57jk=PFu#?qwu?fC2fw8ouiasRvO}KkU&*9j=3?UV{UIB6I9?X=(=~vK$qKDk`pKq'
        b'9ZvEMP)O4;yv&iD!{bXz{y7XncpIHj-G(Gfs#m;^_hh}VoUhwc1G65wdj7^?j09sgY>RX&56V$R4w=BSorpLsUuW*th!4tZY'
        b'nI#o;GEPq}qyAwgJh15`F^i@HgCmD4VgoM9(`)BhnoP{rfPpOi3mMPYaO1bQtfQyqk)Uv2%~!lH0<MR9SROo=CQCdlcaP;Fz'
        b'i?C*j~n1wPC>M>;Ph^98m>Mo^<=f;H!?3IIQeh6a*g?{l^Ttw=P0@Vn*WG!F>RKT0$(vZ$q->EaBe9o-m(ziykS^S+!aEF+*'
        b'H3+dw+*R%5#gf)22MwVcS-}dmk0Z?!T(#M8BLcI5EDPeDqTKH=KE!y+@|Rg(12(g)?PrAp}xwpJcr)WI|!n)Afr9g&yzb$8t'
        b'<Gf81Iuhp(T^*d1*cEDp7qmmA!RM3{HaT|ke;4g*CJU)`)J&;w^$yjE{wmcVXJ3&`%55WYS_Ux9fx%j3WXmR?%ria7)z+=V4'
        b'7f1J)dnr&9UcwyM{(`JJlDpua9vg886)b#sOg=6xeu;t6T_Zp=y{@x4jl4!YC>CDB88(p^twRMwGE;f3xuhKmUcwa*h>W2}T'
        b'2$c^d_wX{Gb6DoL355ya-O@X%%ynFyDi3{a(!rhG!ptx1f5az78kuOAeeUfDko;<JzubiY<1>ZC(iZ&B3IpuF%Ji8lYcyXT6'
        b'UzG`CK0n0aJqFua?zf71lIayHnl8uI|U{D+!L<ZF;~KeQ>C2ky95sE7a3LVXr=wD25gfrb3H^=0mqbS3;Lp^SZD0r=C;s&;='
        b'l3%p6kQ!T(IS39<Q(J6&5VGt3W;2rF!9?V<qymA)C21g=<Sb<-Zd0=V<cq_3}c@!Ck6-auTzQc#II*sTDIo?yPwGI1j4|7AQ'
        b'!mBoV+USK_;EmIK9Ak4Id|X+!tKOWi^%-PyYULmSUz$-4P46Q6ci&_)T*bG;d*`Rx#84vd&I5#QnKv{^<9A}x0~NU+agA?Iz'
        b'h{s5W3U#-_}_tP?GeqiWn!j$R1OZ<ltk2Oy=gs6tWD`9#uRagQ9T{Ax1x^N5n6k`ga>z+aA{^-x!7FnP+ZrkPVr)IaMaA>8>'
        b'v^#->N6QIXunFvQPY=pFCW4Kl&OcCLxeEBMRlD{XdKpRa+dI45e_SQAB)ge8cEhu5Ob>JS%v>SnkW^sr_Odcwjx9K&Tn)4>5'
        b'z=Ug%PrA`ga!0o-IbiU-lCyzvb>gtLlw+{YtoBlRvn2Qiyf{#s+}XWb*ay<$G;i~u$wr%^;U<{EF0u%w^|Z2`F!Y|peZ_gHx'
        b'GrDUjM3z=GgFXx>+($N*RbtFAVoB=EQ{!c`AEv=@I{3AOAX;P26LQcNSro^M>|ro0?AI|3b%qQ3z@!f^|Hrfs^CCrNbQxjEL'
        b'U2*qZQP3NSY^yMNC2BXTs@`N*K>$FRuUUA*XgyXyB#9!QF;zUq`o#}-sgN2i5+6c}t550cRWCIpKv{iFlul}l?TtapP2_4VT'
        b'(-6@#zQyCEb%!f%)Q2rQ8TtfN>mwC!e5ED{zW$C!jWxc_Gt~rg_{Hf8yd^oTo|B|1mGzF}l4=aR!Ab`U2yThS~3!YSMU>E<k'
        b'7*AN-_^2T0LnhP8I<drdG0>Puk1xGM12u!;ClV}6$x32huM1GYQvZUUUiEEoay#u7`&JsHRTmv*h@P5l{1an^IULI3(621Yu'
        b'BgX}XDBj@$NA(DJ>A!E_c6Hq-0R0x329V!s6drF6Z@PEu(;U#oxt%scovH~ydj`-zExTMb}4xIiA{6{tZ@F!gN>0os|b|t%Y'
        b'zv*ICWdJdd`k90{eRmF5+3AK!DmHA6xS1QJ66Kd@N3;8e%VoZ#w18GiyC$i7a&ys}+p@hZ9G{tbb;Ff&&(f-TI>7mj5T$1e~'
        b'{FKpDq@h$254gdFrPigDC}){swrn2Qs#P51kjPe=bT(S5mTJac5YeK1}>c*=i{jDI>YlMD!H$=8bI;08tGk>Ya>yC8)4)nBv'
        b'Z8E9<Y*-bmU20~UI`ut2t3<OoWzISg~z${Q5cZ$mV8C7gW?*{~h8}#1jnfuKuboMTwsLS+#h_(+1rFBHD7iYy^_l2)&F61Rh'
        b'Q5U~FJ;=?}#0^48<e%F3-$>jtyc?cMVFml&8DlYF&hT|#b`ChlBOCFz@T-P-tPcg=JV#FH8?OGCkb|Fv_w%-<Q^2(0`cfw;e'
        b'fYHMlX7X{QP5i|)Aduw8drt=R@pUOgkbQ?8p)^RhUPbU>dh?<plB_ZxFdK0q$eZ{274{V=?Mj$?z=T9SmILHzIPyv;78pFER'
        b'&!&%f<gnMNDB})LnG8PdguDo6ofiD>`hc(4`_9n6;c6zoIRVN|meP{<kzv)t$9^<m^txR#LmiO|Fv`H@N_8`$@6jsZU3*$eD'
        b'#xpzKPn{IW01IM7A;mKIE|Vvmc|twH%S<>1PBo8|}!l@dL2sMZ{4XmVZm9b*VPq8hQOLmD4m_uOZB;u<P>D#YTF8W90)ZR$&'
        b'|3<yC+_}y)6-+2C4RQ)F*SoPu)!v(4aY+zO0knq}S3ZFdOaH#j&a&l(sGyE<4h7C00A4#`Qp898r|8Vk;Ud7}Ts*av3Xf}|-'
        b'7i7=xReLDG4zUvfPuJ<vVfn8e9vyyr;30Kn!hR{jLe{PgtJMrB{||v+?&QInwq(DaFkS8<OhJ;vE$(lPnMgF(gbQ;1)5^b`+'
        b'sq1TyveWFSxMW{p6b84Ck*<lTZ%rLXZ+L1`ENZLr~bjR)t5s1r;%T=-_Hl<G8SAnWXOWTakV{qY+|!MPBI!+>c{{KmeR8ZFE'
        b'Ccjq$>(#M^OG5`v2MX!QXc)<Gr6eXv{bHof<{Kw<r=7OTQ-ne{}u1T;%tT$Sa9aBS21P)60Nbj(^v{iknq(e5%9=oZXcY9Cu'
        b'WbioU8GyLROGT;mT67g^N!nGX7A>u&|GmId9zyVBGd<Np;*lrJT9PB3aNu>Vg?g+{l>cf6hxAZ;%~OS~xruHxG=>~3j+w7li'
        b'-1oHh~D0Sqtf4_Lf2d;fwsXM03p}FJk)CtETupPPgBDHc6^TJL)a)l`1@XqDEPqZBRG^M97xC^RxYYu)kj>4L)ytRe-!vrd|'
        b'8upS^0Kp-SqOTiyn7YtQuHu~oAxI-9Xq^CKZUFPi9_=4hpyAG}qcgVVC8WLNMr_b1IDxU3{-!6>8>x7bJ<C)p@I3*ZlO_ob7'
        b'4UB|Iut{#HcByO`RtT8dbhGA6dR*sPs(@~VyK+3*wN~}6JAPKE8Y!R1<^~^Hz?j<!7-k`X0dX+5X9%_Uidn;0*aO1X4xJz2R'
        b'GfN9D#%!gj-)Wm$;S$bwWe70#(<c=jz_H*!k;b*SspP<dUCDpkQEWj=v2X=mrgCbseC<&ch*1Jr_u?;vr&xS(64GGbz>~k8#'
        b'?_#wO_j6$+fPo2O+kxe*S3DW505%oySf1J6&Dh~n7jZJt#g+`P;e3QAUiBv8=?78-49ah1a=2d*|-0v;9~G&3NfO!O&|S>;U'
        b'{BJJAo9@Y2Dah<EqgSWJSBY2+lnQdWug7RQzIgSMHTj6wgU2ZLQYytMaCqcd9>P-d$!@diAiKf_QUHys0iqaU2K3ok8{f1yz'
        b'>W<m+cen7pv62;8uQ&;CmDGB?gCPRG2Xs6seL+xVm)mFirXKQteZTxXnH2}p^!M|y&L?o+K%R2Hd^`>Ovuzi<HyeQR>Y=?hM'
        b')S!>36{QnX@r929iEbly$5NM#?N1G<p9IUrov@cx#8!kO}@$lH1O08(u~tjfSE6Y4th7)ppt`)*YdtKbARm6I$Lr&iC$b|z)'
        b'=ryex~Bht3+wcD5|^dqxS?L<b>Ff=x8!2@%8J6#C?PWZef-q+qN^e-diDf8{<^bdzung>IeuGB_5{85Kvs?Tg)G<0$w}wW@u'
        b'#;bU{6BN#Q;cm&x`s>m2{`0jCTbkF;t(z#;~|?U8kx32amRVfmumbOiMw>q`s-+VEtXdwUx30Pu)+^wBccQY!ez#A?(`GGGs'
        b'7vYdXC20^r{k^8KON$FPe9C;daK5S1|mX5KO-s#B$GB25I<bMk18NuX=n#F`EusOcRbJuNOz(i?dJR8A$j+oW2&(r^4=`WMX'
        b'z#NI9`!c=vlKmw*v+rcTF9AL-?`8BAxnY_E;zu{qVPr#cW;0J0UO4*uI?v#~KSf;mKbBCKFRFS+CjeT*6K<+cv5{viQ}+0Z9'
        b'nh8Sw^4G#H<<CVS;z6^1AevmRc_04FBQ-NwLXir;(zd*x#+?Ps&t9?hy@I+cPx>i8-<uPGs`^Akn!AO=8bOXz&+S<3+sI9i-'
        b'n{LTGU7oAFQ-}cA;x;2NMN{3D0`wj&1pzr#H|+*%)nGktoeP=|A?KjE1)h{K9>=Yk^wqh98xsEWq(_)7Zo&Dsaf<A7bTXg_p'
        b'&#-8|01keo&1fz@1Op~v-nqdN#()hlhNsBoIfJl$Jwu8V+qUtS$3tCk1Lyef|K+(~e#^3hSWiV7*`>x_j*g_yTsk+8s-z$pQ'
        b'{>SdCg0L+iro(!(^1OIa)`Z=4VK&`aIp8p#gwwvZ(!R}E>#ZJ>HE=fUM1Ws_gZ($)?P0UgPq03&*S6(6t_mkTK4xAUl_D<11'
        b'UR`@dz|VM)40yr^bzjZ4d9NiPkh{h)dh{EZcC^$CHWLt|bTdV3NRm0%vur3U2iZWo-yIihVSIO*&tU}_c;>q^WxqTDf>sM-9'
        b'nt|3!Z_ORtfu2Gp?hZvIs$3TTk!Cctt7!09^_n+iDucr<6~0xjW1RrTrA=Dvgzwi8vc-CyDMh7J%Iyv+-V%VvX+X4s#2VNmk'
        b'G<xGD5yED09}@ML-v4f?M1#ON_O5#(UTd5@0;6C7Uf}1U)q??^7te*l9jn;(=pdm?&(k>mG9;ApYgJMDZdzuH^_=(>70&1s7'
        b'aM+ZYi3nE<Z}+Sw{IcFaE{>=tle1T)3<Bh0M;_@&<7<1prC)|jw)p^9PJJ0_y+WF4M~UC0{RkEmFy(PNcztTY{xm+(aTUn3h'
        b'SePz9JrV;@w4LX#GNCsBr30ZSZD~|_cw_5n>vyROvg+%pyjjS03s-s#z4P~-GPG@V?&;AX7%Ugz)Z{z}A!wjy{-f^s7v)){4'
        b'$MQL$0H0mpqhkULJe_okvv1ve9_Yv|W@X9efwWqo%tcZQ;c|{uB#p*{s`+(xTxSPYxwVoBO3HIGsXrF6r8-;y9<KP6T`!5}R'
        b'I*a*RqA|oeK6{0WL<3{pg~>cZk7Qn6c}I4A5RsZRS8s<)GlFb+cZlF9@I=&S*e#mgPfIY<Bq>IL2%E=*}freY_Y8W(PzAk08'
        b'DorILc`bM{D&HmyTjc{<_JyLuWqLv3*p&Wbswz??;cj8I-75nM^I0(B3}~h`(~y&8)e!eLe{LJn|}BLcv|ra(GuuGi6pNOpV'
        b'^X!FCf<h|&3~MgnBlneO%@jIuzh@sMxMRY}koYQJmtF%p(>+_6(@`qOKSx<>do!QuHWVdnvMCLJA*50D8mkgk6yIEn(Tx=Y)'
        b'+oY|q;-&|EWXA9i@)aJyp${2cUCqHW`voI@s3OKNr0FhX(lx{z!-WNw?oF=ik{H8KbDNG6){T)uqzte_T{_s_MA8_K<+iM3h'
        b'&Q}xgDy1yQKaDAe;GlBB%sHXp%lE@ett(eCA82uh-C;*?llyu+X^RFlzo3Wiw9|+0-eaClIl3sb;aBlRIw;g+lTcBCZED7Ex'
        b'&**dqHb%F?ggyuBEKYh#)<TmAG-pM-vJQ2uAittT}M9ErE7cFv*Z0Q&fe~oY~cXuB`U9isWLc!gV68$FT5C7B310N)vxUYo>'
        b'{OxVcCuI1gwwUrEnr?F%)H+_jF_vP~>XWT_Um>lf&`_fgKVw7__a{Na<vsqoW|v+V8W58OYrTsg##thvqQ4`%I7u(D?i*yZw'
        b'3a_Aysp`g(!_6YM)z>~^7ps*O%TZpNGcrH(&z;E8=npVmwo68K~*JKd8uM!~XQ;th+`qzN$ZV(T+=ry{L0SA{)>=Liw&3O+q'
        b'*Bm^9J2cPZTsso|+U+itq-^M+sRc&NeH_&0;t+fYwB)3C^jy2tSn85RjMr)^q$1pfOcX*I~QxhMbS{GZ}xrYZn4f?)!s9gV-'
        b'4(u*%v9qg&P9rU`uldFGUK%#vef#nuV+{s4r(4@_4Bo_j0k^ltbd%AMPhqe4zC3mUG=6vOb#Al98frg2PK|t|;4K%X@?{Txq'
        b'hr-Xg$=)TRuG`@bPWsGCW5hXWb)a1DtWzaN4d(1nX8W0o+_r7SZK475hJ<WsO!i<8=U`?wvzEuk0jWrp=4k`g0!t6Z5c!2Ag'
        b'H7Cq)$Z(=OU3tLk}Yg&Q9ImUH_|?z~RlVg8@(7DG>hPUV%C(dq)TH?*66-g6Z!XlagID+-0&MX0Zu@pdfBd)YCrYIhmM${Z^'
        b'I9$pD+=miQ=F795!>VYSiHnabRoJzCg7frbzMZMQ|}*jdLOTbnzOZsu)jQEtRL$IJL9#&W|9ZZOa1{g!3L!nF53*~zou<u5U'
        b'lc(M){yVbUJG}6KC+<k}fM1cFFmFE;?SV2-hW&Zt}@^g0bR~&!Wzp0V(-bJZ3=`0;Q_gc-oE)s$3*8PU}t*mjn>$-jBV@~9w'
        b'Ul<6zdEzuED>*NG;<p_qRCJz<QC>(u<HLRq{)E$Wyh^gHis>H#>TKkSOr{y_t%bjoz<c$;yRWyh-~{IXA^Dz_wE27^{(WE8q'
        b'PZGxYTi9q$t6aBWFUJ)iR(semuI_W=+qbuXLE~etdle+pit*XPh%;8Il0xB<Ww%C;I!I^1TH@{>fDPsL$>V-ZbuO4xv6|BDL'
        b'fCuEXz&_RSL}pSeSUivr+q=87wymn(xHU3u2>3vIp1Eutvo34r2~?3N93F$~Z3<OoQR$?LI-5s1Q2zCey5p3Su3F@6NvSWg;'
        b'23XpI$<63oRjh%2S#iqaT&nHTTloe(5vzvHLwdM6GR;#~cGkGpK_{y3|{ic1;u=SG6Ql9aON&%c9JAV0?@B^IzyJsc}HEe^|'
        b'0<)%+7mqNbXp=Uw+6hX3<KFI&<I#3pv{!UU>V-^^!;b8vjaP(ux{v<=FPU{(nE#XBNZ}2li&=)bJv_j%N))JjqZeyH8fjuhc'
        b'USCvDU{b*s<oXhXD%ZUAxG2JOfpe1T?#%VDb&oo}J0U=U-{eHAV&?Yz#Rm!<SZlRSBooA#tDUqZ=br%kY}Fc399S_t^3<S~n'
        b'6u@&b@HZ!nLl<E)_)w6sPIQ6RraBlWIm|ABwG>^0zuC?SictX!~5esS!&uL;AAKqx1sts2o~*=>$MkyvIf^%3hy!4emHim$b'
        b'bsBzIny@iIu`?ZJ)qnxjb;|u-2R403m3-qrU9+QW_-0#*`GTLtv!ac;n1*+MFx@k0D}5xi&SsGNb_67mQDBNl*tt0rl5!+>{'
        b'~aslMZG6aQH%uxG%<r?N3qT(HmaUP*hD7;ZhrvsU%&9Rib+!)_VV7wqu8Cc-+vM-aQ3t~3f{EnorvyE~tqcH#sLie~S)B@0-'
        b'^pY!TVV5acLdrgvc{|`GiPnZ'
    ),
    8: (
        b'c-m}wc|29!`?h_~+4nj)#?13frew~PBq1URAxVY|Ns=VVoDh;wNs=T9Ns@#l88U=al8_`JNs^>@pXdGN`MtmI``7xMy<B^(w'
        b'b#0@VQ-*yEc7r3D?~h-d5doX28UglBK)AN=>JO^L9Vab8$%8#82xm!83WA0T_@2J_B^m(&CUVouRFMEH3=L~OO+Ub^VoJxiD'
        b'<snXh(ra#Xb(XP~0y1li5q+n(q$24MZaw8~+CaLWRejSyALO>CRCt(qCL{lGdSqJv=G$)28oW*zAchYyhG57?n#(_@cj;O9a'
        b'See7)_%2C1a{uObK<6b5Mz7@=m#>T*04>{8dv9mHThA$Ok*8<?mVPn)#h<45n=R)R}a$cyLO@yL|;+BRt3dxf%t1gw2}T45A'
        b'u+~qwih2hDM8WVcJbi1#kh%#hd6KR&^f$IK0c4G)CSo*i0VaB^}vgT!j*uHPUQfwfTo~c*M3=@YWBfKy?LhpW)8sv2ctzj^P'
        b's&7knfWa(&>%9d923^SV4(fQByqstrIGzk<Un>l$!4ku2On6}ut>*|h7_E9%A`Wh=?ksk(!cx!=dnIPLprHA=nF8029&)!~h'
        b'sn0^9qR;eTbtT64m@w@hP5DA&vRUf6~ak_S4&xd0TVGe!wY><Bl5ONV9S~7e)KwCK3B!O5t=b8V+9=8nfF8-(1a=v)qYJ9h;'
        b'Zy`j}nBcBj)boIB<2H)zZZvtmh83kpfW#HBUov+`!do$42PLdtJzjfzhUfuYYjFfbD|~oES8#b(Z^agDY=knGy-)x7B+&<9H'
        b'Nn^ov5sekZBRg29YKxX(#0$hh;~;Q|#mRI8p72UF2AmiK1C#7k|+69aRm!OO@T(y1&)FEKo<27Jx|Cli001%|hN<VoBO#njQ'
        b'NKvBq|F<dmFKv`8!PXvaW-woY`L;q!=T6F{qTYL)(OmX7`e<MrSnqur-MS=0D;1g$Q_}Be4iTSX&&no{j1{FbvqNWizr<q^O'
        b'To1Oxy07@CFd6nq-hqnO_Wdc)1@^dK-^+1ux#i?>j|9%QuO&Sx1UL8l%tL^t{SR%Gh$GHNto`fXP_Jh3Vx1}!@5v1tBLhT%$'
        b'~)qD1kA+gvjE@RFnCj8>rwueWE!v!tR6q92PO(%gPq7QVCMV8h#CCN!y?@PXjU(`#0leb!nDgwu&=jU@E8d~zp&1vaznz-xv'
        b'+9mNDr>QZ$<%CCyzKw4yZ_<&&6<}#MTT~+rjwz@ZHW-Fge%x$c6&njdpL45hwZ{`tV#N8do=<SK%D}S3`z&xj6|;+{4G_*<j'
        b'Slm^V)ps#FHQ`&q!0o4cAnQN0&6t~p^~;s3Cyn~lI-?^|U?G*&fQiQuZ)Bsj>1BAziAGcjQJINq3Nj~E=Z{`uuv{;GXHm}JB'
        b'<TXPZsSFK!nQ_6dp3(A~%Oz)=<I2WdS+$0#3;aJ;FfoNZIIazyRh8<x>PDJyyDrFPg+dsW~`~YaaR`Rr>!00t5BTh~T>hRV{'
        b'kpSWLGW|pv(VV-qWCD60>*mV%fWgSbbsB@Tkt0oONl+EDDWeWS!APA=T_lKzC7f4bf=E>-zBz!AvU9P4G#Gh4KO2TX{^pfq2'
        b'dFStCo?=Mgrc}Ade*m-Ap>{kJxT=!$42v?WP)feP5CmxtH!=KqJCcuryI&?LT*w?)d?E(F7OnLu;MBix;IVmt#y5srFhBr51'
        b'R&{0sUZhVT3aOW3OAN(APAl8sq?Fwzv1YVbCS-;T3`7qt^?)ju1sU|5_s-!oR%#6v~0iMQG@VLqPl)S7lBpX#5m^ng!$+cS?'
        b'ovz>;dqV;YY4hRB!i2BTHCVt0t(4zpdc+hAPuygQW@8XkK1P^4jwYq~F$2Li0duD2mPJuX0n118CNWTcJ{$?TGq1b?|rls9A'
        b';x|zUDEPdqY+Cvr?EFUq^djwFa@{FAw14XU{^)(puWe+I?o5C#X3*llzuyqLQX+SXk$zESy6}PSKGAe<EcQds6jL^kYvp5k2'
        b'A)mL*G$XLx_rk)C1IiECu)X&I&8GKHg-Kv6Zpqjg3SB*tA&<5}O{l@qjDGMuQFrg~RtQpmmNQ|Bg6y%wt)dvHpB}Z~*bJfhE'
        b'pOISAuU^WIK~P_W-87crQjla0(^A9-E`N+4HT&UdUV@v3Z9fwkhB}hI>nkZ0c>A7Hu7@dBMoJrZ$rZDxsa=zAT#sjh_nH0?L'
        b'6&P#SYGTs^2$~KyO1qAO#W6$)$;b1k)vJ*Y2f2)nU0?$_Sd1n+FP5Ajxc4C7T-pEvsY=tf0YHT3dh{A52%g@&nRdneRx{gOJ'
        b'$ZNh3Dg0rh?M28*EW3;WnX1|+kHRWvx<<%(hgrr1XHc?>Uh-*m$P%;R;Qoxninm@!3~26>T3Ng8TU`1zM5g$3OC9NR_3A^te'
        b'igFZ!I2vQx&Plo1oNgh^Y=nBko4!}T<a%{LF6}Rw8IbaHdWh~Xda3FCz+#e%B;l*_VX*i@$1uy_3r0+`YOyPha!Gz&2Bs^{7'
        b';jRO?{GYsvTHFow=Dvgaksx~pG9+=y6r3kRgOPuoH6!XG=T6*YCPC};aL+?3VtACwmG+qoRrzzmr2t(HmQJTA(C@IMK`=u2W'
        b'`{4QxbcQJ-Pu(j@^b$Bm+cTAGvLHZ0-I*q1R=N18vLB)>tXV95Y9mYLyNakwIuM#P~iW~4D4&$fAs?%-)4K=5W;527qmohop'
        b'oJvFM-o*TK1M6Sl2l9{36zSTEuca1>{Jphc_@n(bI{!N`maSp8Obuk563m?uWpa!Uilj1Uhw}ekug5PG@xkDLCy7Yb*`}Rd0'
        b'FE15|~%3C3FC&T@u#Il$AHi8V(W>@$mV*jB^RDoz)D4165><w=0M*X@YUf^PWzk`VvgFE<_&M?GS@pv1AY;Am6gmdph%%JFu'
        b'B7?@aG`!mlDxtA51<#1?ve`{`yFSt@~{j6t#vTh~UFG(<}$CT%R;Y0S`gwhvKW%#zd0OJ#BT$_j^<>=(6L%~Bh9j@eqaZ}-b'
        b'd2zh4>359*_?Z;XQwWU|4DcvtgEZ@HCmWfdUqRo5k_W*M6GRkguOgS(O)*IDFvIjHP`G}Te1$mvyC^Cp7qS=*%$PE*Y+8EsF'
        b'}Fjc|BxguC1|U>9V%#&t*#hM`1bmJWe1i1;MGz5FzLL%Wsw<b*&me4kl>`B?BIb_AY^&sLzgBnJSw?YqX|rNb;Tn9L08BzM}'
        b'(0O1N-mO$t37*J4##Nf>F&p@liHV8MjGjz@YMB-6dW|m`{}vizI;~A}t=p!S%pTm-Pt0hgk%k!qvsga$CXB&!;+v1U1}xS|7'
        b'<U6*e=Gk5g<+0y98G+M>pt3^VS6u65c_%)n<K$_y`^Y#FC?pxR-%p3r{6gR%>_L6q*B*h11@g?n|*`N^m>B0Q+bQR4K)rZg0'
        b'G(B))#_kq)p{^d*mDcb)sp(;=BY$&7S`RJnde_bdcW3t}ClJu*AV<-5bKp>)Dl-}vlni~v(UqenO)AjZQ9w7!pJ>K^{oc|qh'
        b'&Enpj%zsA=@$DHDmiZ5mxa+r)HC!0c`J&*C3HULYb29?bdE@(D4lov#lRwM~+xjZT1!Di2+gEjp(q}{=rq8Id(*i80iv<|*P'
        b'*zb7^e_WMmIK<20WI0Mc>#m;z;gRmw*S`@L+;dqc`F71>NgbgFuZ$Xh<_I@)V_<s3}!BsfFKPb3be0y5__X_OPmU+SxLL&*z'
        b'nws`3bR5IU%%PgDBW$^=tA+i2J>*X_A7G?7Eo&68Hx)Ef9N7EpG_i!wnJct~!<&<mO*lzn>p8pHv2ptAf!tz4Lomk<V_i;TM'
        b'N6aM`Nhp-l!y+}krB2Pwf8VJ#WR9(!R)<^?&a{ifzLn0GyytbjqGSeAG$8G^*$GrEu=plam81PKDRM_+us2tI}f%u*#lyCFH'
        b'pK@vu7n}0M>aTQ0aLmpt*7Q;Wy0fEo9Gm|h7x$=8`EE!ze+?S1s`n&b~at{pH<^&MYz?`w<QZN}}#_Cu;5jQ@h^714Zddnt`'
        b'b#8*|XQdi!Sir6L%RUZcJm9zQfF#s^c7AJUjQ92DKOtn{5sh1l2@D-NOy_V&8(sD16B}R!<t8mu{IlM|gQq|pmTxg;go;bMu'
        b'U{pDUTEV7;vsr=va>C+<I3v-!>;2tMVmv(Q21es<r_B0Xg>Sl3XW?oZ2lb!WpnD7F$Euanc`ptMJ*r838?Yv^Os{!fFq0T*C'
        b'aBqX4<h_WJi=BO%bChGEnNc4(xWu9U@+An*fK$HW&AkU{vWmS2znytRGPbq2h99#XlKA@FSkm6Pmyk*V|Dbfe&uq73lyxoA='
        b'B<#~|osy#5we7~h%iprH&Sl)J*+gp51S`V;D*_=h3$JA$G*3S%{f^BD&vFXP!_8f)0#_puW#zs0~%aj)ebLP5X2*?N=<*zHq'
        b'<>e*l{S-?Jm7iOl+gRRvdz<X%n2nON2iRtW$pfla)yC4YKlwj_Ax=_%bb^8nnCRO;IOji-xIcOKN3V&w4S#c*GGUjQ<i;qyZ'
        b'kSAfljkkXlBTOg?U6z)B;_utk9?@V~MEscp4VpG>xmmXtvc21jh&&Xg8+1$yV49cvK{FZpnYpq>$S@{oV=OQM^1Dp}xb%R*Q'
        b'c}{L1a;pHD`r*!r-E?aehgCQeqTg5#2u2vVsLN|5+Y6&6dRNYw%5YM(OXaENf2VE-4d(-LY{Uzim5PDvozXGgGR1B!AZ=Z>E'
        b'4nPtP05tSDq3l*R|${@U0XWd;D;-8zaOuP3YexL08<Xl+&z)E|eD?mV{ol7l(J?5cK0`PdA2Fe9-mL1k<Ap+nrOu;Y?RF8x<'
        b'nrR`b|V!P>_o_aHwQy$dawXUA3EY0>sTnB=C$Sw_N}oN9GDfI+dy?*0>mHXSc_`?v|8XxQC54h`W8o)&EIV!~!Su~w-$she7'
        b'aCD7E)YxRUG!^B!2eGuT+&`V~4s&f(BvM?a+alb~eck`u}TOME_XED|D1c&5HF6u&rR*yT66B1I+vo7;72`UHnj@C&-V<XLt'
        b'n*}b68NQ1mymU~E13NE_|4=)+j_}EGzBfIYLCmw-*G&wvUmrZamme=!Zr$`7LbdD)+PJ{ynqkUrLKp6&w+VSbfZ**QDL#nfU'
        b'd#Q1A7Xmz?pP9WOxyha2T^e7-L6d~K~j82+gU2~i>z8#stT$_2X#h|fboqj-p>IB&V(-PVnHS6`7R1^U@*DaBl;^{0F~b<YG'
        b'Sbeea&ez;wkAx21^)085e(hA>kJzLw2UHfdB7Fomh6L8Cw&&2E#dfnF+;D+nTs`FGj#eBM<NpDqR2iVjc$`5Prif9iq0gaO#'
        b'p#m1WFB-XRRvQ$EeLm(WOsQav4b_P*bKH5a(IZ~L%T^gncoo1`suOW>75PM?ioV>`p9BaE;ds@JfS1oOcnfz3mNvbxxNorb}'
        b'wF#9{}Ap2hPE_NKW4TRoG(WOUaqZunWa7y3WsR!<-hh>jYVB2lc!wlSi#ctD!rs?hMf8$&LpLk;}6VW#v=qX4vHFR|=vH7HV'
        b'o*m|OEU$AJ5Eu0|2w8}D)}73e{6FH{Mm?kd;E=$vJ;!(V6Ng~+u9}{Zzj+QV-f-EX$4r;54D-k@|8JrrqMT|>`xL!%YjOGp('
        b'B^mA@lXc(M-FyeVnX?Dm-hP*Aws#~)Wr-{SZ`=qbf*AZ<cHahj1ejI4`U$))42n=L~Oe)ai2MWitCrD=-&b3oerYq>`>A+9$'
        b'#Ss);h(T){8;Gh2zg_3BzjFFJFm)(EQ{4PZ;3<?%Z(@#b?B%%B+!Lvk`ydHVld!0vFVX#Ir+#*;Welbi-PMF-YDjzH7k*<TB'
        b'f(NBEKFk;(5{M2PZF)H^bcL0GZ*42wFUcp@iBOwbXZ@HSN%Y~?!{`pHoKi%*9zzd5s4Hv3~psQu@op!FEUCwE?I!GJYBd&!@'
        b'u0_~LMV^JWM*3X~58WiiZox~~dO6w)_b`q5JobpFTV7Mpl-ANBPe(iYe2Wfa^!}@9~1z$EURuINbFW;z^f+%P2O+O@|VC&N('
        b'L<z|~%A0h-anI^hF(L)>$T=(HQ2wF%_c?%tlVtHH%)oSVz_5Z0sdvYsjoBc=v&<=)1o_HJdmSQSLd0}^Dp3$2AEsB6!MbIv!'
        b'(t88OJB{*Cqw<Zg{{}AP%@EHQLjh%{}f?@DOEd%PiiZnu-MPfyCjImA}_2Uh~b6TzJ^f{16J%$F9_$xi#LwrkbOs)BF>J_Xl'
        b'LCy2@WdHZ|0Ejh%d@&T425KIMW;hb_e^%#(dyV%u!0FK=Yem6A*{wCyiRH9FV|9t2vLs?9g(u2!;pyTxkw~to!cOu2LX(`Df'
        b'=cfLxdKt(rElkbK=FLLrQ&@>^aqLGlmRy75BsiN?%uPVnEY$$Fp2_Px^_yu`hxZVl`c2CiQd<S7p*Vvdp<NCX*Czf-%8L7H&'
        b'ubTJMpGxLucG-0vkIJYnc<!xiUb5yuc8gpqQ1$UG?y@><~MMD{hL=rynX}b`H>Lu(1qQr<4YQ0aCIQWkHBu|c8g552j+JmgX'
        b'a5(-?9dQ7Ze!Xd7!h7pf({b>*;rnWW3L(ZHgRTgmj^6VcSCWV`8a<Tr5JBET#15kF2Od0W>y>~I&F)PDOt8HDlwCIma?pS7H'
        b'cKQ5J&h^OodnCBJ0tpg11R39Wt299G<{s1kBncCVON*|7e(l=<OiE>^#W-D;414<r<p;9)4}+=;vf^SR1mu#Oz*HPGq6BB!@'
        b'EQ-B75H$`f%Bo2$Otg?qFcEv;R&lGXWQGy2wb74_9iM&`MO8FHlgsLdK=uGERu#r2O%M2>88TPW8PKsQ>)6#e@WXrQiD_DB$'
        b'+K=uH9_#BqvTBvxCgYaYvvfh%XK-=r=~OiY@xaX}c*dU-h-UZrlTuL6_IU$J>+5V=+`s7V6b{c5MU*8@+eRM9mi7`#~4cMtH'
        b'|zBJifTu#=<rvs;cEIDuso^j``dmV(2jUSSAg^`PUO^hg@x4x+=fdm4-RJ2U_fk%kb<<B}iKswRC2B|E$oHDV-AkF9E_HYa|'
        b'-+xo<qu_%>VRO#VkSS8~frJ;|G5970y$vlhCpmD7Aer*r5MlB>jFXJ_|1K~WhTMe|rA<;$;mgB3#sUN5>cSm7c#vDDQ5+1Ut'
        b'lP6c7J50`tTNdsqYuyM!N7ToV_hoH=r}R)6$8Hv5g-zkgo0XnDmM(4pI)9|hALj|#IIxs|DEQSCj_n>=bsQRJvYfyz>f^m@2'
        b'&-<8^IXQuO0g-U>tWZ*_4dG+S3=P3Qd(AcWicm--e>dFYCZPa`N+5fMlUZpK9^{>=;DdTlH0pj3*Bz4o^aErP--Md`0gX;_#'
        b'OnNg%_ye(^K~?h9WsU}OYk^)s#)Feu29<93aPZ0Bh9Fd~tcO6S&6!Fk8yvpWpHSs>(#(t3z^!~Ca35^QeQc(LunCpGl6f+6)'
        b'q#QxW7;g!Byz9g}NkmR2x%!F3`USk&kc|PAa)^b4i+TrqFWC)o*>O~Z4pRS+L0uwP?Yq!<WD`d&)EfIE`3aVKYJ%U^q9%URO'
        b'5>?gF!JqCV+&po#bT<ra+oxf(kx-GzTmBM%<J}<RAeUeeUGcsO*!<@O=1SNK&88eoUk8+DRr8_T|Nn0cO(xs9VvYjqH)+(p`'
        b'G3c|ef_r|z6m7stKRHB2kCFVvywQpCs7Tg+6AsRynvFvqYwA8{7qCs?M)0s=o=em+1U&*!_&#;2hiwMs`_OOFuZA~d`E)xi;'
        b'?SY=KoD%@#3{32^c8;zL&O{1O_)Hi-jnJNR7pW6XS;@Y<RAZz~J%Ynk0SPxYuB#Jg7eG_g+RIQpRyl8v8q*VRQb}g+Kz=oEx'
        b'^83`5eUd*31$iZ#<G$T+vL;Wvfyp8@fJFAv&${>6>9y^aAfclkAnBxrQw-jPAY!}s-MEyBLOw$G7f;H-Idkbwg@odlL5L?Ep'
        b'-p-P2{XP353wBsSkTt6w`f9IgkGLEa3Z_|DS4xhq@wF$4}sCtzdFEY*GA=dD==k#Ss$nrnBwi2NDj-eDGNb$2yZPOyqzg%(j'
        b'ga~La-k*9H0!sp}?nQtP-P`!30bUM?GV<c!7rK$tS04tu)?DCAfXd<ZA50k`!gZ}OLAg>)-4!8XP{<-?k-!9Q1FY7H3V4OOr'
        b'+*b(m_HHCE`qD*q`&+E+BcYndkK%1d#(008>G`pnn%fa)BdZCyTNafGD4)Gq81?z!cNaKx@0l46SiT9Y)Jx@iu8NW$Y66{rf'
        b'mqvm(+tE%;T;-`rp)HuDj*jdMchMseh{)f=2_S9Eh`B`{a-a0#3O^7c&}+ANgv&0YjWB#|?~#&^msn=VB)rMp;SfueRcq_re'
        b'WE@Zyr_4WB@)mg~lK1UggdQ71QnRN(YO11XpuX6X)Qgn)%!Gbv)3IeKpfxbcN`8H8XCIMSqi5imStxKqaj7kp<c)~vx*6Owm'
        b'+0Wm8PAL%1dl@U<t$qCjkWlQ4>!F1!Ob`uF^S<WBH)B)|`%ZHpP_>$Wl@v~qZav?kO1i0Upz4|#BdZm{ZSFwWo*oQAITp)Gt'
        b'dqf=t6}(?PBu*&L+z>+^J15Srkw#=!y?jZr_Xd#8YHp@T1x1lXuN&N8x=Lk!i~<5~R_hL6D8cCL!OUqs`scYdsu{w_;jy;nA'
        b'A1@VbFh7wt8yDdkRJc8M2d#0?2EJSRZ4;><LqO{Qk3cA#ZW9uM)Bdc*i0661<%D{x2BkN-@o{XXU84bxmZxJFmGgmH#<?V<F'
        b'y9%gfDjpl3yqjAb`TL9C5E!ZeX#Pz7+bC`QID(2(g=Fe<l$X<GJ%JA40_(J*~-}7!qy|VCL~8g9R;XgP#K3Ef#0B+$KmW%T1'
        b'kw24ep0slxj~KyV3ZU?|ka;?U)@jIeJ<TXU5XWUaI3($Izt&9hDxx-joG7izc#Q4DX}S4sn@l<@FButn3#ho6LZl2B64shLY'
        b'=^!kmFNUsB_?D?~{#xT^$!Yn<yGHT^zH_y%&yhN=FC_I~lInNIF^ChS^AiQbv3WhYxPWy201vp&k`sif}+P60|=0p|#zo(3b'
        b'+JEyWEOH?X^SAEy0u=OTO=J)=4Z2cy>zq1>vOTvwy3c~60v4g$26`B1?GP0e<AA6gGWI9PpgEjLc037OZDFH#`3aL3dRu0O1'
        b'&y3dzyCFfgkn6?nSy2jXcHS`u4DoAfl~N2Z)g^H6SEEAS#(f%cM>Y*AvGKjV_d;9&|b$Hmtu(Kd5pGa21EUg^}V{EG4#q+&F'
        b'FI`hSY^rxzZX)P^fb+f1C`<0$IB8zyG3PeDFQ1+j<}=eZMVjgj_li8gbu*l;ynda0-x#wJ15tULc|Du`=_Yx(JmF>edMbGQp'
        b'B?V@7-w%FRf**cpi-iSvHPC^!jpt};oUC9LbCz^F>CwV*uvIGWK7g%8EH4Vy9{`KK=B-peGET7RTtlRu6`DlH=3-==`bmDV^'
        b'$Ml>+av3jrogC(hY@9h+{$Sx7lbsa;+*K<vl77(hA50e&KMMlo!53W~*kRfOKedlZ}RGihbeS8<FF<l4oSK!9E<o>M`86N1r'
        b'%G1vTayGt4bss^qY)sKmELtvhG#B0D4P#`(l$w1&sb3!!xeDd7@XD2WD<H9TjIy`Y<&pF4Ym=Nv2$mh>6n_>GrgS7-Ux$fk7'
        b'o9a!Dab{MFOG8uE8405ykUK)5Nb%WERA|ZLLsB``qh;rl=Jyfxh^k>ZZZGqH`;teiZPf3Mke>zGtyC9k4{o)HVLGpePSoKf%'
        b'&BTvSKIFyI{505P>75z4c{P7>;_Q6O^J=Nl1cPP*P%B3m0;WMRbf&&Z*HX!3GkFvs+{IB^yHx0=`{tPC&2C-{Nt0gh=O?RUC'
        b'9fy!-Xyov9=wq+RJ`DT<+x`un{{qq)Ftes{(^{fptGl!nefFvqkXtf;+BDQX{++6p`^UYFd7$OI+me|S8=LT@W=esj^O;Gf?'
        b'_`_J#c_}1Lk!CHOF3jWILj*XWSMbLLnr`KiKID!AY^y)Gn9k=?Ai#*Y)OXS!Jt>C9mU31MiA+UnioT9ES<f4y%+2`9b6Vbj{'
        b'HW5Jtu2?dgQxOGn^^YmtWJJCFLZ2#ky3iTtpQF6VyJeH!exgj9`rP|4w5g|;O}CQ*9kOCshiicKZVykCIOtiX9$zC!U`Eb&x'
        b'oZ8zqE(_9kb4+k0WWMbo6I7yLKxfVhn_qzebc!*a2^d<|9SIRg#2IV+I7;Oah$S(Zs$tMQMJbC%wfCg7axQ@ax-wACA!s%P9'
        b'3K~an^|3HSU#p$C8e>NTs2zCnQ)N6p<ii*G#Je8PzweGN@I@P}KaFw75OwzhGpN(>u<q>qr!Euv5N(Dsl}i&5ZP-z_Z6^e+F'
        b'd1*4X29W41{3ZOl2hB@C&$C6Uj_5=Z5|O7F)L0>Ja<kc`T=6|m5!(=@kuSzwwq`_QF`o<$_6>^V&Y(MHxi{u2<W(WF?)40&7'
        b'BG@i<$?uzGPKk^8o=g`YMaR@`^B3Cy|Zz7|7-Km4!P81Y_y=$E!k_mfCyqDh-G<~it%bxJ29_pk-WgcYhZtGo0Fv)1x`NY9+'
        b'428*;v&ff{VCh%k=CdBa=eE_Zn2IF0En>b}3&Nr2VO`G)(d8p|=509vIea|Qc}|9ga-F`Y`W(ZE8r4{qJxNCD$9A=*bdm|`%'
        b'a{AUj!Y0w$%t8p7MkDrJ7PqY{&z>!ZCM$iVoEz%o;W~{tYdWIxS=V7x~kwS$V|oE7krEK{H_|mw4}d*QVzbhxEf_+f6ClLh-'
        b'2$NROOXLMk0#m$#X<>>KKL#)IJdS&cips1@&*^CByfjnLf$q^+YK;WGY@SUX7uNkL+)anO8<eLy}XXHv$=9n}e^yO%^cu9_+'
        b'Qy07*?R7R~*jcz3&pYY0Sjsl8U`L99vbgKr6HaH}4a=Kh63y?=3DC-TLNW^}d02xPt4pfb`A)q5GE_qoBVAJZ>7q>=fK?6U2'
        b'iB$()l{CM~|qLll8so%^7(`T;bUfYRgHpm%P?;;aav}1uYRuIw;Rvx18BhI^)vb@nu$Tqt|KXDHiB=M(&YS^H`)TtY{4v~O$'
        b'y=%X{04#rZaotTpSw=d!5~;-c^v|6O1%8xwWt*T26oJ56w>{6lAh(gWKfKo|1RMU-4GD|Y2NpzNQv6f4K;+86#s-rXtvEHi<'
        b'jYB|8e0t2Mw(=IZ}vco!Hh#2%h}OAIU&1s&uGZ{P5k|zN{VQ0j{irtE(&7OuRFRiPXPJ7SiDYS@r8xfUkA@;qkSc}WARCQ;_'
        b'|4}%XBi)hWzuaE90t528rA=x~Z)Ets0CUvv{TM3&m$b4Nnw;{H~>@;-?U=z_28=9Tf{7@i|&YMtlPzc=Z_sjzNjnbu}R<^5o'
        b'r0CNv+)OpeJW!tDoZ>6~O#&>Xsd{xKOuUb5`B-vaWyW;%y?k?C`4WP>jS2J#=Qj@5yITi(IPlc4z2{n(Z#NDOpe6}2#;<oZi'
        b'nJlg?SUpqQmMxunK*`Uw`W~i<E5cFw3QHAq#8UfDAEBt5oBG0xO@h%M_bh>LClGa2s=cV@>R3J2ep~rhm5+IL+sB0IzFl6Ja'
        b'i4^a#f`ulZ(X<mZ`&_N4;Y9Pwugm6qiS)aA{P=PdswkIuGjf88D$=em-q59hOQiRHixyO{Y7!0*?se!m!x>)#MEzX5`5a;L2'
        b'4CFIdbu6Y{OA+0i5kMabM@x;jv@1<{^+793L*u0X11iMqNVBf<?NFf@Ch06Jd^|WDn6n0J0Vh)AMZ;9*2?SJi7v#N`nK&W6C'
        b'_%@e@v4+_hYKF77f{?Joi5B!U(L1iZcylggu%j8`Ex~>Yc@Zm>**+%t;jC<)^b+E0s)muBmg(JS)`cBpB&*NDGEG6?$0QK|^'
        b'n&_m}w+hNE~`=Zz8>%@yysX0Z&Au(SEmu+D#hMdbJ|P9yM5zJ8@L6;Xfb<t`m%gGQUU2YepHj98bqaQPFiWZ&y;Ei@!1aM7O'
        b'aoDh_RMNKy`B5OInMI|ESI;@tPI;4RN>$)<}4=}CFTP%QU&)Zr0{9RD89xL)}_I0?yLq>&r{I*Rlr_;602XJjvzB`ffD4UGz'
        b'4{zI9G)ei#J_mDqkr7PC-`32ei{6WXMWO~OHLf4gU|~jYtJvK?-^9>``oedGZ^^(uth0O99at+lJ86Xeg%cWmS_Mb+w*32jC'
        b'c1r3mt-N+H8)`sn<hHZrYL$`mx3}fm`W$EkWjakv}>jJ_J42SDrs^3&GY>KA=bxd*4(FyzWQzFG!=AU)B86=Nxjgl*g_3^3F'
        b'*a5hu>UVfm1cb)RJ}?QRq41=ANy~gaj`7GY;>hn}v^7a(mV2k~#cEo*RvRd9JZ9i40r&@Ai2z{Y?i%w_VGjRaE3Y;}mv^Oy9'
        b'EF(ff=P2q}Cf6X%LVn&!RVZlIum`y=1RgIS2~nAC|xLBy*0O*TFqLsEMN#%jJ1a`(wkI`EVP@|WG}Iv_%VAK$nGA4>im9L8f'
        b'GwA{T0q)+M}$-<!Jnci_k8~LQ3e_BMQtl0d05jy^-OeiRxrfhRz6M1Fkf92ZYbozl!Y)Izk?bau^a5QOCB~qS&t-x6&#9C#E'
        b'DK(UumY0WOXyy;^z_&XX3a_<1k~oi{{4a*2Y8__6Qg;jD86=SLv}7&a30u=H#v93jA%mug=`l#!Y9ga{5$(ghMB6R^%9{Cpg'
        b'>!-lCeQbb+dPLk_WIR+fk<YI&z$!&Aob!u{n5K|RJ}E%QpS^p(vqH~d^mxjGG^~vi#^P!f9qBm6>o8*O)F@#01B$Ne`EgG83'
        b'O~V&FS}h(V(i=^>W0A1pE)$&%We_q5yM7H&YlmT`9m-0*(AVbg61WkB=7I1>>jv$3wm&JFh3cqelQ4{EZ1?U6W&8OlW%b?R^'
        b'1^0??1%j<>U*dJT>TTNuc&<XL-Oi(nU^ZGDqNNIzTWP~B@XGIH)MzmH?!$*T8WZzuTQIV67U3~2lDnw$wiGc%oUPqdOzkd;6'
        b'U7RiEYUYUD3Yfz#7<)=TYf50)j{mFsDVE*8gz>_eT%UjA4a0lnTl(fgTpxvdmHpUeNtZsFGMxlXnU59O{9@3QLQa@-!f}lX#'
        b'Q(~RS+CTHmdOLze2cl#(RG=wz@@&W&H2)~?)Ke22QN_jANgO4CSm{+=&Q-|gscyo_{q$hN)SkUWMrmwYF3S>on|6>>x}e<`x'
        b'Vj(T5>`hh*4OwN9ob+<T$W4H8Z@@MbT!L!agZ6X`kc;BB#0&}dN4LK<hRVaKu-v}I`f}0LH*~Tm-zyytAh4q?^!^}X?YJFba'
        b'A4)F1=h%00OOQElOA+CZ#JwoF8p<y3%mn3rGDzw8&k`7~*5=NbPS2WQt3xD<xtm!)dwtc?=Qyg5D<1<&o&|<z4-E!qJTmTri'
        b'%3ty|vN78oEC6Z7+j_jrJ3bXRG$0Q9ESNmkY%^8?1KwNGFWv-(eqF$O-e9dh~H2-2mtl$8J)D1NeNpv#0bmA6;FlU|F`osYy'
        b'_$wZLbK)Nkpf)+Fxn}rKWFe9|?@}UVjk8{lZz6K@7wfj5rAUp(PI72}-Hy)?3PBEe=PK(Bh6GW`s@#DI#G8qjri_tDvVPNf{'
        b'tSzI8YJC+qcN=k|dCR(o(o;+@`Yt>6dKTEy`VT7ZM3a(cN#Tci(D)vP8>!(W=nh!YT)K*9Tba19BCam;@%*)d$kth!LR}{ab'
        b'6+jm2q(e*;cBWgk<Pk*d&_z{U}$KktB^bspf1_P%Xb4Y!a`I$c8H-OuH1JA#BTec0`F}>{0V>-UQTNqS0SSq)y2|$0}P5+50'
        b'vjA0lTDlthgSk*v;fVAS;BjciQ}u_>0i?%}<Y!keI`5#gqadt~XfOuOXob)#}I7vlKMh<S2ZLpo)y`Z|B?u#F2Ywlq~CJrho'
        b'q~_q9j(@<!zHzUS*!EiPn8DRz|OCL_l|mEjR13@tuQb1&Tz1=UqE`5&yHYwDuoh6Y5c2)&`Kgn^y|<cEfXqW&<k)5JZa6h6;'
        b'WP=)kmYR=Ri)LNlBt*{w`j#mZMn*oC5a%_I|p^&*=4*n-3WTb2mty%;qLIpW}FyKPjufK_^He%qnxJ$<H2wkn;(wG9kMrGB{'
        b'tH=JbFT{L5YIQ>ub^M6FE}&o!^@rt)EnShncJs?{9ULB6KfLZC3hg3)4jhbz#pL{xV|!MJySZ+FG<Bcu*p;RBFtO5G|IdfG!'
        b'SGgFEH@LdhKW97<3)?ljYr~k(x9-rI^NN61+21#VPN7i-OnpqB$O#2(stGL9i<p@-}2PXV3ZJH=h)AeOqq#;+}~^T173%ePi'
        b'9?0a%Xmiybi`tYTZ69S8cjf=SY?7s{Ac#P%XhC-MJ9<i%q!r0R=ttymIYPu^^$``Z4peTj=R@hX1YtIxw+o;t=5mJ>LoQhU*'
        b'}vJF5c%f=MVL;KcbERq{%>mN?=c;Bp)OHyqv!4`;vliY}b9>o_FIjkvCGdx!}b|5vu=x!hM1QOb;N-sg&2u3}mleIdQTT>dc'
        b')ajG9VU6IC);zK07sHRWoxR%=tZ2vP`|Km5#C~;UX&5%~`-)K|2%N6K8;qV)>B|V$J2+LZczve4`ytRTI&1uxWJI?lx=$&%j'
        b'&Pue)mQp{tkg(;6aPw#k<#aw=d((#o8M@;RA4?E>&+DT2C1!#rRes?ci4BVXCvTZo3ms??{}<f8Zn~<8M07J1(tUi+j@-FCU'
        b'bNJ4cK(?zGZaK#Qu|<n)WaX%h+RVhMNI2d8!x09Fp8!XAU`pIAU*znv5JialU=Hy)Au0tI_ZBnynhBpjS7l}kN8O|Bd3O><n'
        b'3&x{6!<NJtRB3U=~<dE3)ds_7%85g~vlaD>fMM;Mw7tk2v)M$3tHcNtZjJsNNI<j_&ck2QG-_YcO=$o(<$qr4=y<qftqZBqd'
        b'1_P+6k*ev(jfX>5DpBs*AKdd<8+2<)7I<**>Ir{59xQh<QF;WO1IP($1y;eY`~2t8%kY-$J9>#TmRRR@cw;5xxZe<SzLi&M_'
        b'puo<OOI8;x?zu-BA+|0GFC=kxg&rog6u|_gcWtZFP{E*R?0%K)GK^W&hFnVJ(1nn-O&dY#+)_o;s2b5>?Bu>SX2Slue9>qw}'
        b'z4$+8aIo<dY&=5(l?BB~0}ZsH?p;sp3k*)`bH@8I(?d1q&zG7+dsoSZg&*=8brrv{BKM7vYs1bkLo&ZgPBc3to96IU%fo~*Z'
        b'{4~-1TiRcPFZC@&cv+4UK3<c+tsJ{9*4Nekm__#G?-Fj_f&8l<XG>E-m3}Cu1&uL@<GppQX<lV_8Bi4mc?R_yL0x}Wj{2M#('
        b'XP~f`LQ5+r{n15ZF7Z6|;ygJj0(4Sn~qk@iRTHQONqD;Mp4~7>eIwBjmD-(4acyx9k`<)UM)O4BLVn*q&7i@RE_|#`9r^k8`'
        b'2!^I|!JcL>8%Gco9+u7+xIb9>}<smQK#T2&;GuE0BH9F~C|ZXal~u%LzA&FAav2#!1_>awT|CDH|!F{8+R&j!92MGj=q_C%z'
        b'WOhdgN4!l*D!_liHv7*=j@?SJ8A0Hnjl1y_`*Dud}90~pG6KFZN27N87A#-matm(q7IY&zjGLqv}59_1R*VwdF5%bE}xi<{2'
        b'-A=%W{8k%2jEKvYD$yh%WQC-g9+8=##EUQZnl|{UgrimBXp9u%yW=!*&q^86-gJFXDbQUz;0vi@H9s<gSFpN$#a;oo$jC?4>'
        b'03|=>F;JCoo}L%-woJN)rMT5b`>&|>3yC}q@fI{k59Hc<1k%u`12=ks0do-xOEeXpY&4l<dCM|_RM##OeiONmD1f&!XQ;O9+'
        b'gqSP}V$Ss}L(7_AOoeI7&#UyeiGQBx5s5T`F?HPBWwOL({6V93+r9rJ_(lkL>FIoH2>1#4}yjF=#rIqPa#CB_~Gboan@n!HD'
        b'~ZjusMR<zpL`E`#ZTrA%QB)HLPtb_azD6Ifxpa3z#*h6-uDKz+`$FV3!aL36H65s6a(%3beR?M+alyA(B|fU=UUN8;2EyxD@'
        b'JZ0)j|HOVNMt<6J^2S>C;=#kc;AZiff2mV23(D<TXW@Cnio7kfNc#xp%2XTa-{Vhpg@5<$#6@?rjY{5&L9&yb|RuhFf>tFXv'
        b'9z!*bcHE3_q>+K(?Pd#{41TNE&q_r@da4NLeraIesQ7&o3)-}L#)S0_22x?~GA;-LE7#BkO<_n?{yIS7N3O%#^_K~wQ=q&0q'
        b'?^<V6ZjZYWAmg*urKTd55dKrXVcTp5lmwzxuB1jF;s17w)B`dfXTv9haMh<zbd`5&y)ueuGME`SICb>+H1n(jv&tA%i%c(03'
        b'~@fO;uD?Q1;T-6hp?x-oDQrVup@~ULJSPLcQwp!!_KfIs6j)^dK2#8<rF#xnbEOME-sdB+znVtXxs6sn%(;R17&6mp@t+4=V'
        b'$wZqBg#UBV0|VYhzlVnVFlkD1Ty0?1?ClzM_6(ig9Urawc<tqa!WgeRniojv-ih>YsD6+GpzU`A~9?Vkl{Bs9j@k)<auNSEn'
        b')bb+{wL_tU<nK()HBG1L~6~_OM(1CW_(@*?PC|FSs&%7-AZ>|lSF>}0MN_eYhckdhR#-aPn1<?pG;JoSDv&aOs3aj^TS%A@d'
        b'E$c5*i0Hq(KWPd7?^NA;Hp%q_5Ba}R^<S0E*Pa<K(N_btwg!*R4gcc*qoS~U`|ZoMIduOLPrn_*QL)=*RRB?=Zcgta!1#=c`'
        b'*E?A$gA?|r|5z@$~_zIdh96)_4kEub&JAKb|mv9@hcQaV>{SAUj>>Ex^3r)$Rkpt8K92Xjecw0w<g1>o^R;|JCL!%ZWAHGfd'
        b'2g!=gC)h<Czl~G@DQ5o$~|ukucXGgc~I51m_{KncF|>Zvg6((|@76hG|9lrRLYP7E05Qd6h{>t0WoHtg>z!D1*A$Q%XA<nD|'
        b'EOaee+fXT)W6iy_z#`&)G=Jqi*BOmUR$dE{dETl#mTGg}%Gsej)N!KNbZ{n~8Ars*?Y&<0bBp25vBFu5dZASnlv3Wc4SI5OW'
        b'FrI0wwi_CAmfN&EQpdR)z9Bo4R)t>@Ou8;^1$nvUA0!Q6(TlhbRU`Si3{E+cs5!jdP3#S>8>UG;-*#;6arDfZn)MJFghFlr;'
        b'y~xH(HPtPJ4Ebli%hR?%{o3I~88>8<;v?2{l8jv6<sWuFLIPJL#5ztTCjDI5UX6^psbATOrvc4;vwv&Gj-m21&+f!>vd}+@)'
        b'#iMm!Sv&=ZYCU5p_5rd>}N$tbRi|hwz5FcG_Rb!0m`!CJh{M$p+Vamw$ySA<r)tw^E?356!OODoCOmIO_l$N-HbHzOIT_}NV'
        b'uO|VH-kXtQXG)7GcnTwTyYK1!_>It@=JlMng|ychVEV%#Sk7avBEASecyJAtdzfm#?TH3*>Fl6SY|a%~Q0Z=64`<o<C#VHYg'
        b'dE9G^Ihrb}~;3?pqpK=C9flECw+T~_*Skm*ay+aw9y?xoA;<dMpUrMZn;$>64>R-N?%#o6S#Bq_9m$-VU&BW|e5)XOcX3_}+'
        b'@MTY7qWH8A8csP&;W#{odks&D5TIK}fpI6A!H&RaSFd0cvuWCIo1aRA(Hd@_?-2TXGm~X*QOpLNs`gQvEG#!qei#SNQ-nxrw'
        b'VQJ5U?z;lW*vMjEl{2B>JsX%oiG*6Y8JB<GVnJ0|JKl(#0I;bkzIK2K!p#o_sl=h^$2TV2mH@fCHYk4(B%Hmf`=3hrf4*gJY'
        b'wll*UY!qocvp-Oam5#L&WX?<)mqi=tvS7FcXD3wf^G-Pfgb~eHMXVyBv5a9RqFv_&K`L1E}p3IITeQW5=2{Z$#|R}C2!cpek'
        b'Tz}HOtA=2z!j`YqeF*+|wQVizlLP>-k|T7{6Z8pRosGQol~LN73){xy^?g75;4eoYP5v$>bL0bck+P8>_F~Bt!Bq<{mN|+SG'
        b'l5<~l}!3kQ!ES+gJm>EwmJTAVP>?6vpI={#Z--+zFHLU0|^tv-~$XjGf_yKM437aB8rA2wq|Lt;n1Ux_eKhgF4!H`5QJgS>J'
        b'DW0pE7?|4V>$m*RdgLgD<qCMktL5o)$Q`x1+C|(h%=-VT-p_!C?Dv|}nrN?$KM8O8Dok7{m@XD*Iw2K=UE)-o8;ROj_U)yuH'
        b'iJ1lMv@ctQ24;PQ2TB;x#_v`}h9*P_=`RWy1Q7w7T-ec4M@GetT%AhNOlTm$u1{8rU@=eoV0{B-dMo2T#fMbZZ27_+_78E$T'
        b'w3&jd6jke@*Sf4$B$!|*TU$h7MV2yXzt+rulUUvic-)j{_%;57E^aRTzZEgN^*reA5mHZ?~b{=YsL_lS=J8*D>8cJ!gcQmjS'
        b'2WVh3B4YLDhYQ%}P|DHYML)pdtaD+6So{F_3Va&+KML4w8*g700=ek;0v4&zUe}eauXNM4~`_ri#~>*9ab*f3lk>dPS||h|7'
        b'C0q<Pu!@mXFT<RTnVE$sm)WaQK7PfutluWt1(N+k2&nIqNG$OxE5DBmoN;Y%~1RQ&hQfpkU`vHg_xNT~+Oro>=<y4<MmX0)d'
        b'L9s?AjmUObHmjtbr4_cSBkcG<Y>x);(Xh{NM4xS{TyvXo8msUp9@i0X=hm3*$(O0Gn&5(NPLvCgRI9}=X>R3Qg#SHs*&0-+$'
        b'nsoA=F-kwXeow?P46%#T3THJ*5Pb21Uc3)fgqajdtV3PAx*v38$e=Ct(fcYHYK=JOjsX(lFPUZS#6Tq6mf=%4S`^Yw6W+iG)'
        b'g@sps;i-jR1HD;NT+3V^(e8HVmHOa4<u#qcm0-l<u+0d`PE<j4Unp5-YPP&TgC}ShRb?N;P~h%-*Xb0J7fQ&DFukiS2b%n0+'
        b'4Fj7~kIp+C|^YbPCWy{D9L*1`NvY@a+Goie{XdJ0p%`z~HU*XZu^QkWln6+kwKpc`amIwNXax1*ef`!oY*&j&9F`$%P#!hlR'
        b'n>W76n0FK`Vi@csD)5<EUnM*$Tdik7_RLqgNu$9BFlXQ2`W`Ai{-pyA-P81~g3qq9MG`m_kreS1=|;3dJ{QN<@L-Y_Cfr$7h'
        b'KJ2C_<JbdNnC5WbFKVIq%peOV>w-;<0$WMR6B+N1*qpS_*o@5gF>{7aKr2z$fS1j0D-D-yhy9BJW>oH_|Zui@K8M>GF{)Nko'
        b'M(2~4J?l46dCm`RJaj9RgpQKfHfu1EP?O~Ij(gA9k*n=lep?v~`9F=xmR&<ZMJcj<C3TE+Gg2(tv5!6hdzG_RXkZ~a;bSoc#'
        b'rHGrmU%}^{89ZV&@dz^>;6tdkqn+>iPuscXu*T$E@hH~DE{&;b6*;gS+~2~Yz+l8nu}Op`GV1(vQsxZ>8hW`rnriz>*kN)F#'
        b'>d}a(3%+4J0G8rP1CQt)PY5#omtw5i#Z7)-XLS<a#fQ<bEAPQpW_fYkuP3oYI?7M?#I8kDYlcO|1Q`W=woI3AiSPM17Lrr_('
        b'Moqphf_jK9R%A473BZVshOt^&Rvp2klxs5;+sr-2>Zixt+Xsi9cDru*9jaFjHww3qRpe<M;XRd~e+SnnC>T?kc5G%{Yur-ET'
        b'f7utj)mzsmdt_O5irp+VaWtTZYK^BqzZh1}sjn56`OpJika@zU806t&yz^E4)-iW##w+2JC4r8AOc40_fNCQ_d#-QQJaC(&#'
        b'^v|l@y73ETZF=)yzcd-7c1ZILS0U@UXJ1}jChUf)+0J_`BqY^;V25E6Avq^9jwPy*pvx<Ow~h-z;N`MU+Zhol<tN{*R1#V|7'
        b'uMdL2*5S=Nq$}c#kK2Tmx;>cTBn{N#s$bR!RdRcI~mE};Qi60!we;l_g+~q0JYO^9tUlN#SnMyI4V^2d=M5xNa*xj&$IRXC`'
        b'_WH;)56kDp!qp$}%E7GPAmp1PN^|J)^Bo*r%E)M!#Pn0#LHsdM?--rgtp41jmA@-J#taUQk=G`H&ofrR{9*#tFxlP8IufmxN'
        b'>zM2>VUV?cd>_snDfN`IrqyOD#0!uIwK30*}{D?`mPwn3V27lvQ&1T;}^!u2+q8*02St$nc!B@#Ox{1SpblZwubA*ifo&V0)'
        b'{DjFG(4k)|Ah61vj<7mAYxN|xLYpbJ%K9A5HHWVO5|JF;$roYE?Tc7<Lv48n_nx7Fzg&_<dvpxeF`E>H3MH`?iN*!yZv@w*v'
        b'jj_L=hJ;G0Un+c+WJG+?%cWL)7#i7rr{Vd27JBgYROXCA_s!>cc)pX6PF~64`!O<-X`fza!7Yj!)!Wo`WiXKTJsT&Th~j7wn'
        b'LQUpV0l)ddTBE>QH$Q3=SJGMX78C2mZMU@?6CP$UKDk*G0@>YhN{HhclYflL%jO6ff+yoZGX<F-{MElRIjjD){vlt>HJ%5CZ'
        b't#;+@xE<jB=R6E*HfCg1KVLz)CJO^3dlZZJ#8ZTpGRRE`;WucYcrAA%Zv<E?(;o#~|iX@<lsCaI<mWCAEPN&lXu`8605)ac5'
        b'i)lTdd-=FdSldb{~WblG;qP_W=g3L!y<<?BoJtl$zhEl@NMfu6pm;!Y@i%*V-Gm(WH^KX)pjxFgpMO^)$kXs&x;M(YX&*$$q'
        b'+i&S8U#`@CF2mEhYd{x7dw(lRyE%`WvDV4R1Qef=9l-$5Q6#qC(fSXMJz#i0sG8pOm^zF;>CVC|Mv^tFsNUvjT8`eSaYEEZ~'
        b'Er`U;KHbZSf$RId4#z$s=TL_6&B5$Y`|PB-iyso%ZRoxjkI-V=8#`5I!r9%w7nXhxgPf;9f#FlAzr)OT)Ei*Xx<`bu0?oRuU'
        b'AupS(!V2P^ZU(@u)#F@wzZ1U$mfVNC8dXq+!`Mh{qVt%g{8II_YNFd8TGy9y&?17qu+=0h~xAlmrafYF1o7E0|a1X_K8hOKf'
        b'-J0+l~?uKmEs_-!FDTy3UMupDGFy*5GRmC!?fD%l(I*iGcpak4dSWV5InZz`Ybv9BgAqzbH_WD#ntt3skJS+>|bW#cL7wIVD'
        b'sp-29lTf}x`Rk4n-pOvq93hx3F7VSuN8YYb&$$k9zRQ)WHDvZ+$*b0HX=I(ajH4ShwIMNK7;`en{4i37@L@woq-`b}nZX=ne'
        b'_!+rE;opW?pTo{e`dak;?lY}<s`td#1=SCUA8<cCjNC;8{jEW7oA+O`z2I+nzurRo<|1uT!Y53sNOfYI3D)R(GV%rLH{NylX'
        b'Boh2i{wkeB%YrHcS<p;^?lVhE5^8uY`jx2?1M`fDQ=x#w;(cOT&yfH3J|ma;X>S(?94Sj|EByErz?8Y|jffkBefaTOkP{h>Z'
        b'92Qg7lSw(8?lIs1jvpuOzK9C@aTi=Rsb1MxHakrUFX{0eCvaB4;dw?d~lm_&_BTkWebYOxA7vCkTSF4Z+vvA9gSYAgD4+s*A'
        b'5<_pdb#?iC`}#R6aoq70uyBFHW3{cH<+{->JV;^RY*y>JMaQf@S`7@c&3Pp00~zy#C9;vy|^WKJt@w1-(W_ebmSGU;pl)p?u'
        b'bQ7yTxU!1$Q{0X#Hok23u>Tlia4ph7kAH8tTc8k*jix@vd*&!KZ46?xLzA0z7O^!Mo#;Zy^neYRsmhZ>b|8GX)D6l`VmN<V='
        b'Ral$|T9lc}Dx@2DSzw*H%>+wuUZQ`=cRi^{oa7mS^&YuFyTYL?AO2Of2$ro-WG*lLHugI9Rf}M4LbJDAug1Q(gtjTO7$QOBP'
        b'6UPX)CCLkc-bkvc?1;~OCUE}VZCSk$=KX$(tNTFLFG|P%;p5HYsrvT+ar>NOzm{X3=UK><Df65pgoK2o!H^^osU*oznTMnjQ'
        b'VB^>sbnZgqNIT&nJbl$C}Vy1c0ZSUfA9PF{bh01dhXZSd#&f|`FySIl$hd;h8tw#*x+e`Q!tk#1)lMFyw425aJt$3{%{8(w}'
        b'|q5WoCtg$yLir!#VMiDK7PJ8R&98+FR+0;gNG9tHhS!YTZo3_mALgMQ1;7uOK`{)O@PNO4u|h?YrA)6KLV_Ij2_f;f1HU<yQ'
        b'ofrRjy+aa{X|;QKS=i>A#5;;$*te)@!kKTrt|{rJ6}KB=ll9}0-V*?{GDEnF$M(a<`^C}!X&aTw@+$q!Yv-MaO=F~~G_X3RZ'
        b'D5aUnQm1@4Qul-cv0M3eM9PDVXLNJ#rzq65<5qytDMm{m1;%N**1xCN2p!3^<ICl(xGv0OZ^%F4KLH)pLNx{QT__$p$g#7RC'
        b'W~yD7aHGroZ-&2ui@9SIc7Xy$NY?V@Ga_DZZS$-sDoFG@Fx?NJfWs5B%A7F_cg$7e=sk~Hwx&$y+CtUC+8u(0!nndqm+Av{#'
        b'1`omqbjTb_cAZDb354y_ANSgoq-iTg|FqgQ;zVO;V!F>qR{<Y9e=LD1Qkc+et#icU%-w+zpxApmz_!X*vF3t7+ikLz5=-3Sp'
        b'=W5$AIlfc-A!wR=kG6>EX~M@Oa!x5OKgDFCjT^#1sd|t@5KTM=%n^<Aw_l*q3?U+!#s$9qYfN!mXP4-0X1bA1Po7s@W<#iGy'
        b'YDk^N?CDBx+2ciGEfxPch+*sLbr|CK6Ou?kmR`)bxb2!htMdf6&+K$nG-o?RFfT-JVjDNM+i?#&Lvn}7yc9O7IN>ltCFlZ!N'
        b'gIM?4So$TFsgq!xLJ}Vx6!l5!T1Lwdl{ur;s9k_;^n5lSv)7$S#j_~Np&p3TAD&A{y;*3rV&hfacGI2FnZm9NhYM{ZKeBh_c'
        b'>4XUDxw`80F$&C`T>0sYHy5Nh<!_SsLc!@D)n9Mg02SIwlnFv07t7Aodp-qRCivGOQ&|YOd!O`w&`DooAw}HIORe#`cBX(+O'
        b'U_#g>A+mn`FjV-S)i^U{^4pJ1S9sMHyo8P7*f>f3uU4KN9d{5s?Jo1`s=Px+ec`)I}_EK+c0?hm3tVCQ9xl&N94O~L6FLxnH'
        b'Lyj2a9-Nst6+mYGN$M{J!FNlD4D_lMtk6N!=<brGk{0CZDK=ELhAA9@-*@<K`PF`OhtJN3VyU9^WJxSaD__Gw%6!15+LwE`R'
        b'=({Kx%};hd0dv5A5^-%Ruz&IXgd!}|(5nZPJH$}b;h1(k{S4my7T&(SSU`XYu;X>8qW?g5U>u5QlC#4>+u^o;KUewXTf(oYy'
        b'H!F_U`nH}d*NUY6?!0qiFYdI+3lFxT!I*p3=$9^^K;>6{1WL$Nh0PS~2IJKGuS5QdW6Pkw8t8et5qJTir+nq<40sN@<2Uo7a'
        b'7I(CJ??9{jNhZkN<g(!OE6*{#`xUnWW?d>)=JI32-^19B5IQz{(^T%z69t&!IG^GhLIr~xOo}(JV7Sq`7h~rTaP83CptG7Vv'
        b'AgcG*T#l}P26B>NH1X?c3XXZaEd%*pIY$SW-aI5d&<+nx$3xF4~+>b%~Za_dMcg}oOBo-;zB)VK4($!H^M`E+8Lo<N^MGNkP'
        b'(Xe-zG;+VYrCUa{05Zi=lg8iuqwm?46N$Mczkp6wo^Jb-qIw1MjTn=AVeR7&>xCuecbA*c?Ar>*>=L_jNymP4l%mMm#bn;RT'
        b'lh-m!5vt92XB7O%nmZar>(Nxa{Z4VM`H{>$BvOttslwP@jN<;F*1Uf>cDL3e^NJpYDtq^<*=fAg)FCBQ*8F6UAW8ZNn}w?Q)'
        b'w|1{e?5u`=<=JVGMctAo<$fKwk;<mR>I|*E81z+sxC+UM2t}_&o`+60`GCX+p^Ve2f_K#0#vl#xwK5X53J@Ts7$DE$ST&CC>'
        b'eU45%@4F(`duE)@8xrE6i?D|yx9?e^g#)9zK5t41+3=?4RU3wT$Il(N7lH_Mh?;R(5D~fV*8KN<<l*tevj@p<aowb_$8oi!q'
        b'jr|Nnh7^5IO1HaY2a=n*u(e51s~V8I3LOffop~;9f>EX!14Xc9f~wLnsU5M5Kabb^3Td)aAQ}}Ub*d5sJHU@DP6}14`)rZt}'
        b'xL-pRdRJ5S9F9C&e9%CE!}U_YJcsBbna$b&t`Z<VV`wuLgYozB*1X+ndPt15|S-b&^KK0E=wmwvpk)`F5^2ZKX<{f7>oE-cD'
        b'Zp^r?0M$hcB+o^iP#Je+1@I4wc}N)KmB4hzE5qdfJJM8NCe&kdoj%(!HsaGJ5hVy68+Q%d|yDBQ4x6)%xIn-sMIszy2A%|4{'
        b'zBM#R51x3WC8R-?{D{yDd{o~$Bi-Rj_-M+40vl7SE#TC33&I<ne7Z`$o^`FnYdQ@VRrdpCF3trQbmn5eJA1`vhmia+AsLul9'
        b'pM8NLVLU8~umod!3M`KEQ6cBk?2~=OqX@M=xRafq2|syxe%;-7uvcY!V?ZG%k%iTz>~1*1*T|mJL(Tk<#ZFI?u*Ts@zQ7Cit'
        b'psVwQA=-1WB)D#;ClL<H?#RbM`yaXFA)2;{05I}XVYaFa40@lXngUs7R0_yJivI30<P~)4rEslzIHpq&Co~yGxHOy0(~^R{o'
        b'>hI`F(iZsQ;F>8~DlRaSzHhp*XGAINe$pw@4AWr9~`*(#f9MU<&x_|2TM>fw12@R?mg7;`y@L?e9*2r?|E$Wq<`QDNI!gw!+'
        b';vXUzA|AXD*F)Z;H0+{#rGE)_Tn-rhbdXSp%3+}yJ(%ZhNYlkw}*wt(47ISr9D98mGT)P4^KC*Hfy^fJv9e|7%=-fMvi%s0M'
        b'DuE3)-r{52IKvP9L3KrwXEsT@plU1Q3szKxQHVPtkO7QIaFBD*T;1_e~2_qQA>M|V4W5MrU?AFjMfmHDyERhiu{FbZA(4Ebo'
        b'vZq$;Njwgbg7|o+s}z_NR~Y^k#_$BGa?M@u@BsUOeAQ+=rBeD&B;mh}SzBEinL$htWbTXLc-Gr4PC+IZlZhU3E2iRe+y|8Cu'
        b'b`%In`J^d73bTUb~+tEfK~LCsxShZGM4$|6^PIflP}n1IKeTUhr9ed4s!|43Tzkrp!7vs=*n^CMUA03#9A<%!vy2cvmPEhLx'
        b'=Y4pU=C9w6??9({(%w!zcc#3fS+0l<@;?N#E)C4ed(wV-4>4Vq1o21mlsjjl%iRwC+jdp>7I1lp6n$B!WZ!!%oKd9)cEBnb$'
        b';VKxCks$NFYw{K31{bZKVznqtvj&p?Iz?KiU{wJ3PjJFkFMbg<_Na5RMN_=63J=MI^}h(tVx{zD$zT+HP(#|vovOex>#O@We'
        b'CC6&L1DEJAnc6l!o7~AyR<=Sc%yc_p?>Z%8NoJYQi_j2P``}tOizr!tUgNjGrLEu34khDDwwf7Glzarp|!Plu>jPYI=OnnTL'
        b'joFJq%NQ5Ar@{B+UG35=8lH54vrX?FxNsWnD_TLYyGn!N6;~#_kYXytcLvuSG&P!{<0^-xYdIXi_l#O*oF5hEu;<d$dyKo@V'
        b'e#P7g|PjWyMqiVxY%gg^WPWodP_C_oJV-opZxLpN{~<5ugp#8%0SaM>NHvSb$a46D<=jjZhiUHA35=qwMr)aD!Bg&otC@$c*'
        b'=>#Wi$KnSN#(vQdjU;2!DLh1u7tR)bj-4^`tW*&$J8Rzdjq>>_3hN-b%8LWyc#bzH$#};x+s<ub55vuS+f>)V<IlEg<9dhz0'
        b'k|V0dej0pp>DhgUoXy!XfPyDA)b>Gpd%R`Q^8L(SY~85P2eWU99<XNA6j377MHeE8iXzn1M7fU5V~R%ByD20o+46p#jy>C26'
        b'!r!>J+*O}>991d9ubc=}<6!?(xXw>U4jvEfIzkGB%cw4Y`_oQNAe{uV;C}HrkE_6Td7{)-|i@V3-Jcic<Hh)w%fxM7MQzw+D'
        b'_{f0O<>5<^GM8}Y&K3$D<!CgR_!+XcZ;IO%LxW0p<upnHKW=i~kWW<-SMoKP7xMtuKlSy~(G+;3uY13Ltq^d8g$}C7bAo;0z'
        b'J$Ix9Bj%bcvJsSaoV%&%x5a#d?ECn@J1e-;bVcnqQufx{{OPJ!Kk3Vh!A;v{&)BDO(0e_^<?e@v88v-=Swr=B`VoyfFFjJe-'
        b'!?+ii+1A^Oxbb#?8V@t@~o3`(o`|0b)zgf}UMh78SzpdFs+PAH!ws3q=GEKx{yK@$yPi7pU}|Zd1Tz>wel(rtzJ|x_7de7Sg'
        b'OOp~#@++p8_%L|kH3`&inTiQl`V1vGB4ki$yv7u_R8V1a|<6Z}_|^7=kz5LcBO?fJ=w^9`3@HZ#F1SyvsHBYd2D_oYE*oUP0'
        b'3-U+*ZJ88VsIz2Y=7(DA>I`K4=8_Juu%)DWzF1gVWwV(^ZjVyR+7iDLo#iE<l31eBiB?156MtW&<PW0#+qhnfNUQp0^m2dff'
        b'n&Gjtvo5&BfMm5(`ahg>`;I?-TedCc!E%k+Dl1|=sjX2=mQ^8?OI^=9zjrVxa-_o!V}*!u?%r+H6lgs(di~BkfR@`itkfIBp'
        b'H*gQDM^CX)}g0SHW;*8vi1&dVg&EUnoOk*6uiN4*Y3RE_{Yl*pEd1q+22J!pR<$cZ6S}jqP}x>?=ZNVP|x<)jTyL}%&`1!Aw'
        b'}lN`L70Sc<K4iy<vK|OiSw~eo^?bA?3j2JsRlzXl(y{lnM-2yi~TG$8md^zYd%{kQB7DWa}vx&@_$wWJkvq9q+$YlRSFxy8A'
        b'vvY%Op(^@|yI5WD`~X$`#c_T6^m1ctY}hBVSep=mGeNd+;x|2qc*kpZeZ+iLRQ{CDCkryov-@#?vHye;>b%M2qfpd9STx(OG'
        b'!+;Tya6Hk!2ndO<fI8-J4Yip1nA+USDf0DHnB<xRll2A8>+oqVjzQT(8Dal{Ga1xZXEmpJoh(Z>_?+J4@8d!}xMjmn`T+zm-'
        b'Hn#&9@f=C6T$&V=<eGlnDaC_(@CWuED+lwsg7(e!RLInsseQi|0~a5q^9AD+TxoRFsEiw8c?;}sm{Re3?z;z;SK>yog3}M(@'
        b'Da<I61WByb%)Ac8WS_-YuGB$jPD4zuEKr}X4<x;%Du;+w^%3L6M)E9A!G#~f0J)<>kAW+vO6m^aol6ZC*HpZzk7w>Bi;{>5~'
        b'y#!Z-Cb;3FQg$;&1$njFKq0$;#%o)vWMlUktm_Itp~3TM_ej6BiVGbbED8lmbZ??AECg>QW~74yV8=R@gsSJ-1bkg72t4SHd'
        b'}mhue=tJ?n!(hI4ZAzlpnWfA_;L>Qtarl<!e0r{K|CR(#={cvMo#+IDNa>EOj>QldE9>K@sh^3Yn4J*K->2zL?tEB}QV*OFO'
        b'2CUOK?2Wlv`7zIyzuj4WG6|CHGr(Xu%c;4}&76lHV5S_rV`#l{u@VDa%KZK{n49R)s;HvT&=ieJc@!W%`pKCFkM?OWaEd)BV'
        b'$0xf#u;M0L)vIL1frnqiUHl9Nss+D9j_$|sv11<NdS>9sUefZ0cz#9#&upKtk^ivuT<%1x20U;Z4ffjk99;Iii?pinBG11D>'
        b'rpeIY+P<V+@h#Nfe4n<mm{xplG}O{-=AVS`T9zG_p4<%%p@LCQi+g7ddpIbxmWsdgTv{zCQb!T62yh|^>&PG2>;n{K|wWAdd'
        b'sg)0*0g&LzxQH&hRgypxl&BYrBS@80i-zmQP>eh7QH2f39cBkc1Fv9yJPq8)*UgCftbFo)?62-_uatUf=e|;k6hNeZEhuH0L'
        b'BvG?f0XW=N!<v1`FP+;6RTAmt$S=xsY5l%TP9%Kjk}1&KVTS(v(9GXuJIfs>b?0DOHK#KU`<2UON5NELZ8L0{T72S<cZhfeh'
        b'9sxNdpdA<0-(5*U9wIxJ(AKh&c0?CG<${52d04(mzmYrKzp{)2Tm3`YPI5HSDc%qGhEL&tYNhoO(-mw2^3uS-~R=hJIRX3fN'
        b'q8Kq?{qu4S4xxo#d1B0Y$f<NUl;mRY!fnGPm+Q=6>vXNS!AgB83PVBR9+fpcOHug#2`RgfyOx5oGe#XQX~bd3@>AQgz)5}@n'
        b'*Pfg*V=g#;kL`gzd;%zH~)o=rF3}AYyIAcmk(z25?9qZGQ;PMgSFZFt5D&+@T-%VN>ot2ywlS=oeK_CX(gVD69aV>KQ7;+0#'
        b'I{%`buumO_1OGd)#DH2t*8WH-9mbzy<a`-Z9DsnHsSswhX2)i6(cHZHR`FR`2~@8RtMmo8^J`WdWpBF8iyt%ANxI!vBVAyx>'
        b'LWy?+PqN_|g*($pI<2KOvb$tMQNjrSKZ<f^6WwLSMC4Q*Fx_%1zIOhK>InWyE)zhR5hAV<GnIakdBF5EAFw49cOJnr_4>`XS'
        b'G&tFTqL_dPu%T{WNO1=iNQ5jwpN<$VCF-9SI`dkpI_o%B!>Lo<wO?3R2B>xvP<jd#{H{eOXtSP(?piSq@>#lTO&^gytn{P~8'
        b'M1X)*dlRK61z;k1OsT$e9m;d?{5UToMME4fuhcZQX;2}YS9r~+8xy!r)s{QxxhzG|!V`MaL?V|Fq++Y39$l3|lFO}cyA(X9L'
        b'4QPI>XG{hUHT}Q%6-^@g7{=dn%7g_VJPe1kEZwtHVmPm*Fs|^HvkHijB|eG&|u0i+2obG8&tArOiga%Bt^dQ%Va0K$x3R-=R'
        b'S<@Is4^jh6QZUW|A3|{f?r$g$fJ5?81=hg<sb1Qe+4Zt#qefMp2oR>S|jYiUH}K57B;H1f}{dZ0-zPpu;B~sM5*^O0O+g{v6'
        b'LmP2Oem*B?D#BpRGC)3Q{4ur2hkVz#40OZbl?*30Nf#EJ8_;cj9rVovKn{8l(bfdu<3O=VtVc=&<exx<$W9-KNasHO^tWS&I'
        b'j{d97_52jyUvwWdYfLY&VhQQ|$0$gQj@abqt;L+%RRmH<u#5bVXwj+<+E<R&MPwS2(6<yYmgw{g-qOlui$gw(gN2<xMJgaWp'
        b'Zu6X^oP|G-jr$k)cX2JEfW0s0yE&=^2(C^&bX&d~eKp_Zv-;KN1?DjcD@s}jDQikHje{IKmgAC5CmRBLf>OAN*u-V77BE4e?'
        b'#d%WJiH+N%zNPO0|hW)_Osiq&PERX8<h8F0gS_HI**GSnzw4xaYmw{nPs$vSn4&G5A+*g0wDF(tMfw*4Qap8zS_3_1PyjtR+'
        b't<-AI_9@dZ*akR7nO5c&J9P{sLCSX0PYJ5K+NIHlj{f%y1*V?Z#H$pq>UEY5KtjJk3cyV0dffgCX*CyH#-`BS{&&wVRT85Hm'
        b'-m@t@pZ7$_xOcw968auJ1;I!E%wucBhHJ;N_ums6ns-9v$UXPH6WD8Ujnp+yW}%9N$lz2*96Bp`4i@B{9_Np?+sS00Q0{~|G'
        b'MtYh&hR->XE!f##OhEtYc{GBo!%FJb!V9fOHu2?1IhT++FE@qrEL_#B<&q{nm3)|mox!ZOo@GY9wkmV8vlkUxa331DDmK1aE'
        b'Kpto~FWfwLKo=@Xlcs+j@C9E=eS6+JE~p>)nr*V36}9Srx>7Ft9D^=AezSd*DFp4kProh93icN~X;~o%c-0;b_MhQJgsc+$a'
        b'^RyF+?q;fi(JVAvXOregiXkzD1nn=Eg|L@bU#lVp=ZiNyVBSun>7fc-hX_a@>d1<QG%O<dfaJ{Prq@CcQhCbwCb4Df|{WG9J'
        b'|2|c>{>%lFZKPWh6o<n7*uB3TL_Y+G*u7qn7GSo#Um1B487rbKo`y`Qu7cqDC}aikcCm=S{kk*K*d$4huGgni<HC{8!Y=uY0'
        b'|dn<SZo=cBoJphwT7fl0dpN$8H@GhHkMm%p9V-6a!;NYO+-4xpq{_>$(uNRV?+vd&`U*jv>J!c4gAkkT#Heqij>k`#_D0gE>'
        b'$J58NFp@cU5odqkBaL{D^q`$RV02(gJ85$hq#^tZ8UB9Xcp;6mz-n2A;NHxpkL(adzd1GIZ>@Wqf#2CLHzAQ?3fW19U`odS1'
        b'LKtJ6KbB+4MTVf5F>bmHCOF@Uj9-vLvT<c<4?DdvNH2)A-M3Bxa-NC4Va2TxS;9ztrOvpBfgVUvUcep<gQnov7gImjp`?2_!'
        b')gr+L?6`H?8(grYz2?th}m*@_8_gV(S8D1a5}!$YCeP!<g-q_E@Pu4-1Vv6T(#^w{F*^?c0J56b|veS)+`2^-_ZEpC-z|f!E'
        b'1aK6GmR@@~{l~MpZ=uv-nGhbS=|oIB5fvq=v206Bra6&pa<|ZGw!FzDv`>T`)-7s`BovvN!B_euhkZknz*v_42hM<dyZx-V?'
        b'JhcP%<f_m`$YSSD8#b-EmepMTFfk--LeHYRn?vlPglvFsnuE<?8-uROBe&}ktE-Q2tEjNtrMb#s=72s~5yd{5$u0pzppxORr'
        b'K2>Dejhf+E{SfKadTMxs#fc)DgUg`e`qM*Tx%vydWS`_@9-$py_6{tod&GvG|JuafhzSnm|&FB!RxiRWh1^{Xn#mqLc1Et9a'
        b'&0eEG_LjK38o~YOo(tDp)5X)$U_uc)LeZyyRCtl-i+*|dV_R|!{T3phWc-+eC@-{>oV!_hjYeMlWKYQ&I;i8<_U_W50{5?^_'
        b'={mX(cB3WZl^yxaj>ZHzn^A8gWk~#ohmurP#{jz{33Z40w-6P#;I>zLYV1v85#01Mb_EtvJ-VZG1SeYKXaf^3nRN6nRa;zP&'
        b'Mi3^XHp1bZRgA6_CM*+GUjJmU~AjWa<AiA$`!Nz^{ML3DXzo<8L7KC>@O-Z|tw>G**F@O#c^$xlTftb)waV@iTzec=4X!3&^'
        b'(9f%?%=i-W{?T+kv0w36}NtB<ooMrU3a#})&qIl*dCVP{T$F8E=aFud|?+n^teL51H2<vd9Y35DF;Gsj5C9fz%KC2zhjCp*S'
        b'1lWhc^-i;f_uX}^CBK^o#@`cC$1CSDO{JU!Xa@^%!)SJRAF#p~h^E;n?@%m}+3pQoS0dxeuZEYRmgx+fk+PiNvgF*BkZ|<in'
        b'U|+2I)4=TrT1Q_yq<^3+vBW=Fd#>ShOjr4GcpY(d!;xp)fKpse>_|Ve$k~89)UIvYzzt2u9UCh0vHt<#8~+%at7QlNFSjx`s'
        b'4y<^e(yeo_?WY)j7w|6-^Z(q>9a7Rt-s$g@3ahC%41}GV_Lwd0L0UJbS{}i!maX`3b?X3Wbf(=G1XxuF_=D?%u^SsVlfi9<d'
        b'rNLI1NZl``ei<;>sLQk{>iGNJ~eZhnu&h283W}@Ko#ett?s?$lJ&Ff6|a4Rlsn1O*6jWaNdM>C@wgh?Z@}9fOe@{-+Y`8s$2'
        b'VAYV?jCWx<>LsWfpxMdu!m9l{E*MVYY#a|s;2+>c{N3m%8kc7g>}HAY@KbdQ@t_Tf8I)2hFS1M<IIMe7o*AaZSazyF0?Fj(e'
        b'2qV|;!1$=oc$0_~_z|*?QM|;mW8ZYyY44km~Ul^=eM}t2+ks?D;{oW&nla0XinJ@$bHpT^o#`h3<SyTI0=o$ukipAkYQknk)'
        b'WOB3C$39_`1uNwi>JLO?Tg>;aYP4jfh?`s&I^sctR<W<|cBSww=4Ch_5&8Od!9jdv=n}t;ELbEZyi5=lgyX5RuD3d+$$~}^^'
        b'Q~HNF3c#qYf4x#m!2;d*$F;a1gK2<Yf@_Jy5wM3BHAj-^cxtL!swAbr@Nu-CP4N{KFzKfCh$3=ns76nf|8<jhE>vPFbE7%4l'
        b's;SSpxaTT=1bjzs-AcmS&=8`KzWPP;x1dtfV}<_ba7AWxW2dtJ7mx^T6ZhY#9cn)-^S~Uj#tb^qyJYF9qZyI72Oaafbp;(&e'
        b'X04TL}^ct)Sf&j{`@ROOw#4j@zXR!lvS8M6EK*G$<UprNNvv}Tf^?y;<&{&iNkRM*i!{%-qLFmwAoBaode4~Z{hM{&Ec*+ik'
        b'uG_d_3>v~Y(9HiK!Y2Qz$!QCPJmaP&u)Nj$_KPAnNA`jA2Brfq^1P}Rjy*g6jB#FfvPpWVrH1K4t{(5l?v|ev_?~um8V_-W+'
        b'_)as3(z<LEMzMvp1)IVXlh=ULOtGzTsSZ3Zx*qxEf!iVi1Rk?&TIKp2&U<g1ND{%3a@YJFXNnL8pBxoenXh68J(o+Tw_aICs'
        b'sufczjg?mn?Lj&c*_GH&TVY|_$3?a-&IY^CM;N}n_5|M;A*bALt6kt5{I5wv7fP_f=H#=+C4k@5kvlV-TGonDymnODzw<L0Y'
        b'mERzc+V}o~DrLeSyeP=R3hO*X{^n<bMBVSf;}Z&VTwOAK5X2Z)9QLq&_op&@N;5ET+*Qm0?BLIcDOK_pHm@fE<=E_`3O}5Th'
        b'UlN#+7F$0{%wHY$3k<y4MT<`dL}CN{7mzm5|_erH!QqI}F<ch+?u7d~a|e^7ID5d+?Ed>nPMp}_Goi8A*d6hPSirx$B=ACP('
        b'3TYb-CI=pyXrE+Oj0QsM__@Mu76&1x^9omi@Ur}K!IlZkZ!36yE^_?9)VL;o_nY?`)D`+uf_{U|jEJ1KlrHgsLsH6G=v{t<d'
        b'pg=G7`S(uXgz_i8^IbVs$o)sDlZMb^3^}<Qxk;);Q$RvCUgSNu6%1W2XyUpM2?KEEfQ~sMbf0h&cvCJ8m5L8LZ-!|v3JutH;'
        b'9O{;tt1lP_h-nCpOq0!X`g3J-&#&t3PY<ayl^eE0*o68G@YhP!Q5ZoPX_EXB&I58+xScY1Fk)}Kffmw!0YuB1MFSLK<WJLD_'
        b'm;45U}5lce}kanT5+Uu9eZCE_A2e=DRJB#&5yA`ws`iMn+q0igE)BF3)v>ZEK)n=H`uEg+#``GswO{kQ-(Mt)6aK$qs+wHtZ'
        b'd$-vcWCnkI1<QXo1Hvvo6~BImOKE}~@*Fo-_Z@kf#pfm++vDqT+Qq#@^b2=QSQ8g6TtdxzsQ1YD`<4P9mih5gEV^$aDD`;l?'
        b'~!lP0cJUcDb(?HzHj$s?G<2G&-bZO1yhGp7caOlVs`Y|1BgJhf^RBzu~N`XMjpd9@;XO#Doo1t=Ai;7Zm4NX&X&tlLR&|!1j'
        b';Ub8nM6<sZ6h#=;ZV>X}*D+!jg|7Y?|AGmm0@v{FzZQlnA4HX(=3YTWY**dm*hx&`=D~T~A%n2^D(z2B1~S8KBhFIQ2TTM;='
        b'1<KzBgztn%som@{Tgei@{FuM!kvx^Dst8ajWx(F?bS4qqCPh#b`&)|AjRL-O9d7At`Fkbs}?a3JyF;8z~^8ZNYz%2e=lVPBG'
        b'f;pJimfFw&q&p4|~{Gq!atz55d6v6n|B+B&sw>q9$t+d&DJ?X0!9uO5}5`(^T(L5{B+o$HkVs`ig<jG9>WzDmRq6u?x$)Orf'
        b'IQ7g7A9Cou>b)(Dw-Z3N!CCH8O7kpdlE<Q5gJj7Ag+AM?guqbzZ6siD^+{gZ5Dx?ib&_`-g)w@Y)T3;Rrk*ekR14-)9)c0Uy'
        b'T_uz7}OP}1~)2wjsV0V179V<A$Pxbp=$^%o=LCuX1*FosXfGhN4lE}LvbdX13h-E1U{F^csd{RA^zBf4UzjIXoz2Q<IqWLO}'
        b'DdE10fq-m~OCE!}z!C_X;_3WBIpcp3knH3S4tOLT`hHjP5(w&<xPPW_${Slksd;fNX7C!%5(<%)qxTnIr!18<dXJa)$M^`N6'
        b'5mZ?hoie_WL|bI+H{u@qGvvf&G@*XZGH6RX99XCV06ha=gCRVCA~p3EN^w!v;TKp<9wwYT0+?@y1afv^-+k7Mf!V!IgrleNT'
        b'+yGCk0guh+p2B=d&OcEGKU}as9Kdv50~+AF11nvdCiKdE4|{>2EvGq@7biDKels?sk8`%4VUk!6e1O@z27>QYfZlyc1^)h^H'
        b'<-`k`II9p!(W8vELGm_nxB-SM`06tWPIec9+c1seOdUK;#)VM$d+tXX+<r@i1pmd@7E<p6(1{%Z#D^d)6_yjT47glP=eV|&|'
        b'lV?@C{jF*0I4_eZc<Vz9@3cs6S@1fU>UpJGFCGzf36Go)2wd~B}c2^8pg@~-%pLB}_32N_@UuQQ9U|(hz&GL-#pD=L4ChOr^'
        b'hi-5+IJZHPVHQ~=TE%uH>QNV`16xivzKD<@Y;ED#{FN`8P>Q{Pt#-Z^WeG#CU-iT8XG}|xEKa9ffX>64mI7L{iGi<p)yS$t?'
        b'H^Y<6Zzjyd~UCrKuB8S(UG?RiG>_`yUh8ZiNaWw{$m^2@p;no2MFp_E*FH{JO|Es$^PkD+^C=?*!z7a0|qjd>&=?ZG(dFEe#'
        b'L1uQ;00w9-q5uVxh2+H}o79AyDPpi}A<A%W<eOZ+leukQ=13)WzF6pO8J`uBs_>EZQc>F|R6J{*n<@8JzvWX2Xd=>&}`1aef'
        b'>*O#C(P8Db?QW2bmZzcd#)HipKD5PY(Z72laR0F@OLf)>?jz^JpcHY_a`qQ`B29B{FLgX%{lq9{VZu!Y&M)z=jDPATSvj}kt'
        b'w>C*f0(MK;Bm#P~l)2{2cK`^vLq^E8<%nS0IbD_<b|D!69^UkSdx`2@a{d?0rUKUcIrZBC7znldLZCj>HS-*;cv|LOojVcQP'
        b'91VOk<x1&begODRRAEciiM-Rs*J^eDRUrAg>#7W}DfK+ODq#zmvzba0MW4{z$|#C=6d$1SWk&_riip+u>5+1XhD#9jKR`qdj'
        b'T~7kyWm^6%q1j1g3`FRJBSrLe`lFBj?fUFHR>K_BDR|5x~}t^vzTC{`OlU60<<NFSE9yw`ohc6`1oHTJ=v}QO4&xS$;%hYr_'
        b'4v37=df}R6yuFH_}->=A<IvMri0@p1HlDdl!lv<*pWjY|y3ArM6;v8R(6q<X>6A^-mDQ##DZ);FXjZ_}=*aQ7aX|;aH6BU3U'
        b'&tJp84PcJba})Y7oqa`qz=0akcA+l_^`2m<YVhm4*}FyiJ`jUIe9WRarnrtu~Us%k3slRY?$AqzjJ%`fAKfW}&QJmsm1+(5|'
        b'@%gy*j`yYW2qg|Xg--Cr(heuxo1;l(x3dJ{Zfk|lj7WmAFXcvZiAIAn`OWyX@RD}564Tcm#g=p$&4l>eVO;GDR*BupfP)2ly'
        b'5?MzicE>HjR>?PzI~c?cG*2#HN;aX%_99m6pRu8|ixQFEH!*Ax1wGcCPV3WCCU=qIJ{NBs7_Qxr3NmAa*t<owNeb~Gd;i#l{'
        b'l7VvR>@FWMsafh9l0Yf=K*aY3>8!r=qgs%a6_iAZB)hFO0asl(=wTv22mf)k~b(b!bzp(Mz1Y*!NkJUT;pa69JkJ;v1h0QT{'
        b'bo1;2}|92w=Fs@eUP^^L=UINTY&gGMDdtGa5dQrUdg#$UXTl{;~foqV2DPq3lglqibZM*pY&Z6@SSPVSI0mRX%F9>mn7)iXH'
        b'7agqGvKT@&$H0|ct42HaJ2QC0Ejd*?$UDG*RlC&1E~OJeX+S_tLX{%OK2{EqL^&e!q0&bK@J1RANg>(tf!vv4`q?8D_4ewSC'
        b'|#Q6ZoWPVn3_pJaLSvQxqz$X7!??8?Mf7?@D@N&XL-%)mSMx7if*jMX82S>d}K^j+_pvrIX%EnhT)E|SgW&?@ro1YNnBWfQ7'
        b'<a?C&Ozmry>Nfd_e?6EVjbeliOPkI1XNSha_dgw)#o(8VPjs+`;NsGN){i^KTxaW-DBZO4o8ERMHiENsEqAWZWrnB(KlSi<`'
        b'K40z;>sYOs&DlPaZnw?0(XSHSp>m{*57-p<_<Q+H>S=UT(`*R(3R@l#ra}66kdN-_sdxvI%ljtrj{Ne2iC?<CDM?E<6Ny}=N'
        b'}9x9-(+?co>vRrdDeM$3K$-d39^1t?C?$?6HKhm?@q8rc|WHw}5}!mnbb|W*D568+~gWy#(U<ZJ#s`HIDpRgX;XttKa>PqQ{'
        b'Pg0#(CE`-K{Tc+*PjrJ~1BoFrz$<3|MR(x!HAGY8paq~BT)f!-FwlDCK1mr5SS6_dg06_wckKykBYJ}V=aOCx2&m;}_YlMMm'
        b'xs1OR^0aokzc5uVlmzfnZA2bj}P{Km=jv7Yh%!T?s`t6@#r8#{TEvYy4+Lcl%sd5YAz*ALsJ(TKeIq0`DBbVdmtVhMSaT3BJ'
        b'YIn^g$0d}-f`rkC_C1fydXT;S{N&r3<%<|-{cf7w6NxdVrBm5w)uwg(j$0tayq_cgboVMWC+B!4ZHFcs1ZEaY2nI;On}*(ku'
        b'6m!PK%9*x9@`Eh$loRXHcn3l{ZNdIO3&LZ1il$3>LUjE7f*JPlyOvI>gGTu;N)!B#B)#_9GMMG#}yQjNzc2HPp5Y;0~=itsS'
        b'ElMXxxF}`R%bvSUmAS1=`eAmcNCGr5?whm$q9F%BPj<BqsJjac3a=mS76R>)Q8gt)|1Ww-KWftBLJj;i6qoBMw>D2SShrf_5'
        b'v@@7{OppfC~}zb?#({x)z)wEf+TLFb3Z;on<$;jHsM6V4JtD9*CDaf(wMPDODh_qfuLy`cCCl{dXX$N+1Tm5x2_4e4W&>!P@'
        b')Ad<x~Ho%z~MWh|~d1EDtL6^nl^V9oSP`Oyt%{tp&487mHtAcTa(E3^L^L62_1iC-WKEo86O{^^;eWsaf7m-J5$cwbBD|Dzy'
        b'kgSgoV?@#u=iQZ?2@_)WJN@(yWnBz@3?~0_=-@?c8oO7Gb{Y`E`j+d*teFN*==2HlPIMdqTxE<uBLIi2&iipT0~FL%t`S=3%'
        b'SBnpr^${D6tL=eBzgE(2|9PVw}q-ogv#=4SM0Um?_f4m^9$9@pqk&Z7X}2wXz1bWGMAt88?l9Yz{2kCt)u(Oh;ag&zhePsG6'
        b'h;%BJ-|fS|Ha`o`<g(Y^H#X4SV<8J{GW0e><fsNI|8Eg_V<jO*F`sS>;?@%Z^Il9iJ7UsV$_gUG4!}7Ba`T!i(H|;F`QGA%u'
        b'$;{N(FD^1V0*RqNmRZ@CBy{=z6@S0=I;`=tHqiQs?CrN7IKEvx$iY+y5fW3Wja?U3i#|C{ABws^7%y+@n<fBcRF#x<FO0<39'
        b'EXAhhHefHY1H+GFgQ!)la>u35kvu{D<)-Gm9;>J<XsR*<O4gIJ;7IWY^1;$_8zI=EM-%?dUsU<@6?@mTQAxE>70;B=0jEHOY'
        b'kV4y59cNb&@TKFIB6u`!@u7jO(#Gw2rlbvem}sh9M7~iHX7K8742I@vR4<;NH^Jb7m&fJ1UptYnm%+D)GA6=RxrBLsH_M^|<'
        b'}&s1&+-{`b|w3TgZB?$|3rb#>D6QYRZIl+n2zk-sEDEMs=J>!TZhqrrQ__f1Fy+4Zdm!7wQDFSPuNj%55tfD5epn+J<Fq9u^'
        b'z_c28DOW0Kp<jFF#Ff)<G*$4=9~WeMY`x(&=k<=BgR_5$}yBexyA}!dBQHCrP`r<EV2B=?~9_=mhC8!SIa{28j%Pu-E%;c-('
        b'~>W!1E}<z2}`ODH~thnr=1Eto*XvCfO0e+W8LKLyzmi$ub6cf7KMA_i)^>Qbib5GwsPe}g(^i2(DpGdT6f2If00z8$`;gofN'
        b'zb%OkXWV)oS5Bv9%XS1D_BZ6uqUv{cKi1`VCSF?OdIH?c6*nUj=wesL;L3Xa;6yS>;+jIYlGBMItH#^j60b<qGpu-p#O^;mh'
        b'-%9$}nV;$VS_qal9OJj3vcgI#t91HP5ty?$6#}P-)bA~K_R6x47^+_@eRJ8JFWe}S?|!?~(Om#*m(}cJ`+f{r4Ii=XmQ|!6H'
        b'Yt_lR9PaYi^)|#`{RdWNTw<w@npF$>2Xd=TzOT5b6D3Mj<+L-F8`>-;}BW+i}6`zJ!ApT`>${DMkYhzux9EbHEv{gz{h;Oh%'
        b'm7t^?d6vYbt8=;8040Ra7WGc=NKlj56w1K4~4fHI5(E=e^c28a+dU!1Cd%5@y>`@3928(hqwvnC%%kekq29n1hev*Vj%I$Q*'
        b'w;GB~L~US3~pl2sB-`F);iHX|Z_Auh||fABs)uC$++Umyj(58VpoYvcgc%)$rEPlV71zMz)QFe?hW8+?n(!jnYS1ho8G{#<5'
        b'4ITwn?YUy5rP}j=OXeP!85|XSrJKZM1S0Qp|rRsV(e)5*ohW%;~G08Jm{xSe*K0IL^%x%pCl$4$O-lZV)VB}EJ^xG8}c(@t6'
        b'JY0JKB>Hl<zLPx&9xgV`rO6VwlG)GAmfnyfXFK14aY29ZX~CO6acI<ae`HRfpe*;)O&ruALVB;9m`fbXKm>g>tD0%@vZCWmk'
        b'!=QyWdJ$R9zW7Y0SzeJzwo6`8PIUy7PiN!Rydw9v`S4`0YukS?)15ZK~3lC+;e>0C`s+{N)K&43Zc=Xm{QH#sbqsI+%z47pm'
        b'>wx``yF{nox_5V$)+pA>Upp%#TX5p+N23rMxl(jb{Wr=%$!bad~G}`-}vnBdOpqw9$+Tp?Bm1og|q+ev|4ROEZN<2soYKHBn'
        b'?q0|Doe*|8wf0+l&;4rDMvr<vAa*#mLlV7pe(aHAs-QN(F&@*+E!UFzEr0|_$6gde{o%O0jxy0-P?sg0?G$6z!gz;0>!=Tt!'
        b'?^`xQYa-jfD2qaTg`&9{KSBc#Fya>HAgF?C6oD{_6|L$8;mp`GQSXHl^q-K*K!OVLIqo9|#F4~US35R!VlX;2XJ^l>>>Z^`y'
        b'c=}ub*)*)Py<s~@1Ff<{0@%SjOM&?KYe;+><|Fdo1z!2gZhpkqt9>hDtc~`MK%jkE(&6Z5W>9F!s#zXs115E5pMCcxkYRN5;'
        b'A<J-u2@^I$wdl`wmSb@S1Y@Skf+DUJ=W)gA=j-}bO#HV$v5^oxYB%0$>K|r?wOS(WOc$eYjsQ|j&>h2{&LafCXFPhBX6&}@s'
        b'f;C_MSe=LpBt9u3RN`XQ$58=1*i%uhVpf?<);l#~BswKVN`(vo7WUd1$2fcWo(%!}gzw2d9#l$-$|kX<l^X7k~Pw#*eG)<lx'
        b'5rPl*gtbAY?EC`lSjUik05<nx3K>Oe@8kQ6j~Cvim&aQ|m0wjCiWchVP#PB7F?aDnK`atBDXv$}#6nv7t$q55d}Gs+Um9kt)'
        b'3VeXXwn$W`D22bbGtrBXaEbkOeo{8lEk>^4|-kWP-F!^iV`WALP?c*iZU4_v7TUq@vjSbB8?~BEY90sY?{fCCWV|b(J#0B;{'
        b';JejLdaMM4jm9Dqug~?tRmNCtpV#^Lj^XCxrvl-{ThKZ_%L?{BQT3I7!(k#XNAmauSHR<R!ZeK5!uZ-)x51I+V4y`Qczrq%y'
        b'r0@-PV!)YrX9BLZL|XK$)eOd#N!n%<oUkbG>@PrsjFjgk~ET|<WJQ8r9wsS!LIykQ}CNb)$;Wa9sZ<*=p>uQpzdNu?OX4)Fq'
        b'B&A7;E)HmI;Y+$K3pBUde<wt~lx%^!~z7>ufxYW49hz0P@i>Qv56ins&amH;3&BNum`MoPC@u!)jSoH8L?nsPAyodJZ$RxvY'
        b'8NPC{kXb*9hPWufX>=ZS7bfVrLi&kt%l!?tWuhRAYWXgYQK^U0H9xJOFgPZKZ5D`t5f@I(yuo$2XLIZOi=`C{P@pZQ>-sLi2'
        b'BehNf94@`t<P=KXRPM7uD29RAB#(SNY70+w@`D@Y#zH)|yZ%tzYw&&svvVDrUzZ}!6WGATG->#ML(-I9nI#bmZqmRMCsJ`BN'
        b's*LEt_0LLcS>95}2{bHcNuxuU?NF~y3P41(WJY}oc`B~umlrF5A<YvNpVuU{At*QcbM}A{8@QJ-lPdvno)GKYH_wCNC#$FTM'
        b'@N&CQogWpNp8uXf67JHCw{VT;9w$HhY~}hmyw?oh{<iEBclM7f?fqLMrgE%V#(qYMi2k*-4UoccfzKk+;b5GuWyvpjJygi0;'
        b'$QR&%`0>FpBHGO}-jemT5wYgiAHinQEH|dylVt_e+gp1QF?DmKipe77?IAZp%HcIXNPny1ie-eh~Cp`%tLGiL!_R{w}5?bP6'
        b'*B{1CGJa4{Y!HMF}>J&LH1q%Rk}_c{|~$}HRV><t~FoofmYo&B{q5f~3B(|$yk|L2Op1Mi*PR<8iB?UlN#l$I^tPbfeCl3jp'
        b'G1xHb(s_(m8k$>Asr|lKrC=kSBWAHdB4uS-B3gQ`A;LH;BsoMN7(LurPOy+t<f&^}jZoXg(50YD-27h1&b=}xy2G<3_H__GG'
        b'$BGHE#IiaHR=WXPq-#{RS_X_Xsl7RTZ41(R^Fr<B6MhP+e=s)PoX<e$^;fqg)q03T<6RW3&UwHc*Gm-N*1i`a@|EU0KkNlF^'
        b'W|m9YzX?}gTzICTfwW($pgk-TF^1A>wA1?8tsr-A^!JvKZe4@N=2XC_QX(-PV@HWO2WA9Q|$TP@pC&J__<Q7T6V05*siN-C%'
        b'ZWjU1$BeM(;|1smYN12A>VM?`V6iB^PomTA?$k@Q8*EMp%6tpZbnLODJcW-hD4(6K~785pk3eDYeMMSuIZr-tVF%a``%Pn2M'
        b'F9C@E5aHeE>1=H^1#n|vqKx#s{To-i1QUX*}OP1pT?Y43xq>Zo96!d(dM_^jG7CjzwJj<Iu>4N<^{8^%LZ*-R*VOY#F#pD7y'
        b'X>}J(*+TaGB1?jsYYeZovrP-(T$UaEL1FkguW<jrHloQraMKBnS`Tp%<EfMA0?DkDQbTsmHXoW8$g#z-`A<|NxtU&(oBOT|J'
        b'qW@eHB+X_Iv}ZFe@-3+Dy4S|QhLe4*jP@&X{4;+n!a&q5pXMH+y`Z|vav6WO!V+n#|Bc+&Z1|A!Unu{|AGacIntSZ$g_^&d-'
        b'=^2l$xwv)ZEvu{p9d*X)*B7cLC&PCiH%j*()uixi@r?VCH&9yu@uQc?olcFjP&AsVD;>p$LorOmq_D3Bl++A5mqR~yY781nY'
        b'*7os2pQkuos>8Sok1Gqa^NOH5Yn%^LL%6a3z)OvPG`8316@}dw$$QL}SV;_mmk0YHmcj?K{TyPZZ>s&C8@(mrsMUw(jpc<o_'
        b'(8s2YZ?t#UJ2a8BjCk{vYo>GVub%bNN>Q1pXoVk?*#7=cg_l#biSmQXIm#oW)Hq>w0CGZ~3`OsETIrRg<pqWq63Ig1s$F8gd'
        b's>Ja%6J3IKVDWNXGo8*)_=53qaVBq+BCc11(@KSP4ZMMsLyyNnc9U|2R^;-6!1ygm~?K^2eI$h`)Q5fua9UT)GN=IWg&Q2LY'
        b'>uI3y-Hq-#kc4^$Pi*uo_rl=zet+AVqsxF#%8h<NXhC$WUmM0u+Mt<pZ+|u!LW@vnW|giw6lmR_V<<~s3Pk0_ThaX{ykI5Pd'
        b'eM*I8PAe+&Zk{@aldb0KYk%s>RH}58#`!=h6+EP?`MI(fUs+!kwz;iU?k1?NKc3vPvrBjxuK4>T^nxw6SjT9Pdzfb?Y!U(=i'
        b'?iSu_Z%={EBq)1y~V=<-ar~))5GusQnZE(HK6tUpTw_qYQG+TU-C>lqiO}{D0ST3htpGg+E(IR)-Rt7Ua2dBy&&!ri;dYTP+'
        b'ud^w}rd<WG^`m*;b>j^i>E>+YS{qNYP?gaz3Jsy0!|YeJHN@8J8y2LS-BM*}3JDY>X=EWSWMfN*dBjsmX_iLT(CMah=poj*3'
        b'dr$R)0tf_G>LMDbg%f6p#V1$h_+r9M~SV7=psI0Y`E)qT}^R)Hv1P#K(S1VlEtwc%*(JuCf0ORow_6Fo&D3h}?;mzi!7{2#s'
        b'XXLlvaFUas+uEEHI)#_FI~@*24OiJuyx(|>tZ{1P9}Vdf1#{gKLm_wKQF3m>tWgn>T@UGx7p%0Uq6rBjB=f$Nif$A?=sB8ik'
        b'0X<~d6v@RH5f#^VDQ<{!;Iv&bh5@I#?Zihj<sLE(h5>`d`bNDQyorvG=zV1$|kSUXd7{gmGnRh6hbt<g^IU-rXtrHD=*xPW1'
        b'@h_^v8A2=~Q@JT)@JAfE(Jq^~cV*vw?G-n_I*uUPzm*dbjbt45ZP&?|9RyykMuub%E?tKXD?e1_pB<>W-HbV$eOCt#F|oL(M'
        b'eDx22ARpI1tDnQq&x1J02V{oP$O=$*q{zpPbR)EtC;Iq$6fiG0m7$~M~60b5WVH_f(?^_sF(dQ5Zx*&_yVPy2IVhxZ_>y%r7'
        b'3(iOHko|S-?xoWn_+l*lwtB^^>YC5S-LS{#{VaT`O>eK;U!UNwtk{VXb#sYUm>`$t{q(JoF`19VP!a%90w!5*4j(Fa&J6v)a'
        b'p(3FK-gRoKO$(-O1=~K|r7$4Y>m?;^wIb^HmW2iGe}{oQZEa2IqzLp&Xq4H`^Fn}Q-X68gY-qr?I$oV$fRNewdjp0}_VPPq-'
        b'*BRlGubJnXvv5M4Qd7cij2~bl=$bqJI(I^37CDDFE8ImL8GawG;a1zV2D+TM`O8|IJUGter0dEI%&><cDFShdF>#;yx_I%uR'
        b'UQyW5v(5!rX2`Ki6h;^J_4ovn7>I%J&c*Y?{?qoKq$!OiD;&%Kj}5LWM!Y1KIL$a@+RYpM+tGo??F+VKjw`+s!#yd5I)#;;S'
        b'xttI-YwW_89sS=u7^V(#K#pIHnF!#uTb+~I?Axq*VJO*D`ln4I~otBhD48E0`t>qw)@(BI|ECqxJmcL@C&Xt4*Rw8PKji!-A'
        b'9%w)E!A}y4~sUX&yhZ)OD^D%H)Iet6DS_J~No7P@W6I)uQ0Y4%f1b%lhK}%&wp~908n34Q)d)$BxHh=ni;=|#yq%;^hbM`)k'
        b'XvqJo7DMd&1sVlWb=BuZWk!&#So%TtHyz#_VqrcTNP#@_*R`HJRN$=rR>BoGisuV0^Xgd-1VG=H>!nC3xXkfN-2eu*!p*rnr'
        b'4+as;{eZ0SK+qC(N8WigXEv(xfb63z}Cjtv|GUv^~W1MwVp)?W!?yz{Lr{!A%fIx#!tu>)TDyd{ddyg7wZh3W@Q4mjty+^d('
        b'MKc)!jjw4|JBOhn&Y`;-wKP5k}TiA!lr<3`2Ao{K9M~hxW-8tf5>GTLzPdy9Xo+#G$vxF(72M-qQWd%nNf(e|z;m3U!NX<KK'
        b'4_B7boXe%~OzRHu91Z-JdZ`yT{k_jZrQYXy54zZGS%gO36^TJO46<Wqqo#N=AX%(}&lf+uV%c}2B{QabBz?rTc`=vS~$<6)O'
        b'?7=(EkR;>zCBBNltu?sK|>r2Ws45KaO6q%nV2Or~koG|6;W9Be$cqt0w&C%ahUK50S>-lDXu_cfgu3fn~Y~Z;^(Ny;m`#-Y^'
        b'nSHyWFZf{#HI9YC0WEMYcGqib<R0|B(TmDXp1_#iSa2vrBhOgQg9*9^ie9^Ttpsn{sq>Ot$^QkiP~!kDK0~$NKV6~SZs>-c('
        b'W!r8pa^NoysYsJ8VtpJPCb-k@?RimuUrR!LY0wc@h(ARFB>^2tR{;gE&gzuCP4|SrAX?9l8!3(S3n?l%2shc9nkvNc+XKmiq'
        b't4#+Y_6C_NSwfV>tyic^(h#oSsJiD-fY=YCEbvQWwh{aL~*5x1o<9%*nmBs@tQqpy_t@W4y5Ik@V@rb=v=>IuygWc-SDKET;'
        b'O=sz8DQ47?xTVTMntn&w|_aW4plqh|(97AqY8Raf{|u5I6;YVh64eNmy34`(60;4A5IVsE8j<13MjK_Wj|ox&f2T_!5%U`rH'
        b'SSH!pgv9M`O8e8^%Dt{UDKMEWdgFdP~;5&xaA3GAM7|?{F!@H$3MC}+EL3Z`&UExIT>R9{4J|=*CDJ99pzSC(zdx-Aqo5TJs'
        b'P|5A2`?{X0fKI>fueDCR&jkB;EjBi;QHIX?iclNpB4|B4)3f4vIg+@(A?B-<GX}mXRz<3W99w)*<lbo7{PJlPLHKyl_~8JB2'
        b'7#`)-18kY#FLDz9iA4TFNu%X^ZPFcZ^(g6=_6;<Mg(BbGL6V|B|n(Tdu3nb%LDG|jyB?3L{Qz;78=8S0}SaoI?g_RN+i*+3!'
        b'}A0MvO?vX?@1<jcE!r1S>~<aXLt9jH(rn_7HJlCusNMRp2;P?({huUO1WaqF^_329!41uvw?<N6~v$RJ*%R5G&YGMk73KhCp'
        b'yz_k(#1lq6Q|h$=aQB;3)%E0?Abgm%0*_TEz+tQl_R{jotX)o}ZLe;6Z(G2Xq+Da8nEN7yE;8uQ6izfk1|E#7o?3J)WEO+E3'
        b'JuOCMjUavVMc8NkB6)FC!`W4apm4CAXC*&8$J2zdXfxY&1TN~>P_{Gufl3rniTV}0(Ry_;loj-oKduoBd%=$}PvSc7afhXs{'
        b'lpYlN?}OXRHBjL<&UV#(LO6WQ)$P(6Gz12*_J)Vzf?(gkmebp!g=By&@KUNM1{cyN5|UXFs@J6-*7ftDz||CvvUi&>P>J<u_'
        b'1hr~U73>4I(FlzKF3*cI`A!qY#$GZ{Y>DXz%q$wX2I!1xTh4a%rwOTg-nNYwJq53KQr^U1h>JM&^<BfGty-JR;42OC_yy$n)'
        b'U?#Kf?Yz5UZ~H1IC?e*lS<rnUE=D$`q0$O~{a`%w#AeQ-w4MNs~;Kq)91BDoKTeN<xy%$&FA^6eWb}J=fLq+&tg6_xJnj?EA'
        b'jX`JA=SUi-5?YprwCR!RYb=+`G5lYH^-o4OqR(<cZ>?|G8zcOHZO4$pA^=WpQr?`qb6r^@I))$RNU!#7u&yyXEfk}U0O{!Aw'
        b'UG?g??`GP^*roDH)4uYQk?x6jx!9a1XtiLoRz^VW<yEG75_V(CiAr%rJ|IMd85;$u0>7(D0ya@Per>OdQ+!9OIh3$xLYbRjU'
        b'Ldz!G#JTvfuEz#B4GWUL_w{95^r0bA5N-L|4zd=j-X^wCq4W6>%7-r;tSZUYX*CHZ^*&~-Y^K0)gHMH*5(n1bvKsk1ETRC%j'
        b'pC5N4cxF|q2%t*1stsOZ{OMy=9e=yZ8^VdC^J<KgAu;H786<E#9wB3`<eyTN|=)ww<e1M*%<>n+qWEt9(w(9M(!M_THx7Nyo'
        b'v`)-bq_u_GA?S#+7SFJ_H;Dq<Qk6Z5~@u)QZQs=jOrI)7qQeXmqfy4!ALrwI9a{{!?;KPmuyEzP%Sd*@BohuxJ7jq>qdqE#`'
        b'#m=|J@z8(dKY{uuCN6SmBGqWI&QDHVR7zFw50#{64r-M{Bq@WZ-XNeg2$0xPE?HBql3AO~vJAxd8e_%Z5mPWo&-R@)g~eSI*'
        b'10#1wbE|>a{3TsT{!pHdUGa>^|%xhd2_~sZuq1wW;7aDCLt6`O2MSv-OzeM=D!^>tW1gZ5(y9RH-o&p~lyqydQ?4Y|OZCx%I'
        b'Sf<ZjN6EXG@4jBL;r#WG2hw~9;lsM3_&tvRXV9^EG`w`-5~n)dIRtd+Ue1cGB0w*!?#F?zREW~%yBGds5b_6Ajzyjgfl#iCH'
        b'xAxq2bz|d)y{uN)mc=wsJZw#foa)Ix7ZHeng^O`2Dg=r_;IX~ir!exAOT3<Y_q+(EX1q5+V^?6AgoGV=@o8z9dcS6cQ@bV1='
        b'rGA|Bd>y+@ec+d|UsOHUEZ?8Tx0|1(q^Pga365$dj+<dgS84q~DWY8rM_)MPbJAVc|{+WhRPj<v_Yt&Vs~WV19`!U6C^5f}A'
        b'@Ei2XPnbj#vBsfHK+t#ja&_;NkYDP-VWrNNq)2bax&zzR;$Ipb00U~HDumOn}QyLFrC+se~3mfU1_Xm-Ccm-x$sDn9N!)AWe'
        b'-@y>rd{r|=hsLwejFwcU4Gv+#qOz25bW~u`1PlEP;R$+d(vRuRWcLQyvq4NJKbl|)*!)9q&y)5lw!78f$Tch||C#u%8bDY3o'
        b'{Zk*zqIXee`XT3K%5K@eSvFJYh?IEd{XpsRUr>Y%Ii1daZzT7yL`?IxV_eKe!bD@S4+C;;&x;-}xB8#@!^o=Z<bo&*a|{}E^'
        b')Z!I`$UNj>m$}bViB|7sk}!0w25G~J2-FlQ<13nQ62Ll=4!s2P-g!77NaGyZ_G&beCP2iF2)m96mNC=NM$O478SQ`1d@AV-O'
        b'a7XV9JT)h(2=X=Pj~+_%n};bp4C2h!1UH2iw4VR$kszaBY5e>v#7}2+dS5KEH)N)6$g;Ow>3&tqdWL)C?OA(Xs5Ir=>AxB)P'
        b'~lc3t7Gm_tSBJ<CE1Km6O%{fk;mcbju0CB~P^R0OO-2s5zy{ZQLZK=GmTTl5D+Si79r|AG65o9nFWsQA*VbuEoDHz;trayp~'
        b'^>^kr;xIg)774dH^6Z*>=(&Fl*fO5;ny?-t*cr@>SbNY=U?$^}%=ZOHB&}B%rv&Ypt5TNWtP23nD1@1q?1<SOaLVmN*rJ)mZ'
        b'fn7i5_Gsi77_XEU`+bz>f3u0ahbDBqR3Wre_|tO=@Rs%m5>ve3XL>^*d#O84UvA_R;X0oJ&bAvbWJk$E>96wNy_5x@T)O?az'
        b'h4Y<s`8)iAC||Di=CG)=j|b&3Oa|El<bGKqEjo}*BOChM#w6cFYVa+PE~8m5jKL=@nEHym*p2c$@_kW>)+xZG)?@_HR1OpWB'
        b'$=Usl>0-QHfc#@_1CmW~<(WCND;lgQvGoZ=rzc^}1lYW<mJ1@8z2U$eAf1GV2h!UoTQX^?;a<$4C^Z8$|a~&#Z@X4~OZP@ER'
        b'Ob+r8k7pB)9zj)%04kWCOGW<J?3LWhvzg?IfE$p7y)n$q|g{w+g5sQ;^WsUPf+v4Z=H;^znm^PSeM-OY{VGE32-tHl`e>Kx;'
        b'I_(GWg_Y_-?&U{1AZl6TUFPq|mw$rK)=I){3&cW2gGoQ>z667%9i?Yw2X@1mxv8waoYNlb2dF;0|<V*>yvEss}+xw^#=$5H}'
        b'lzeS1Ts8L7)t@H?j(g+`zusd&+Wz@=nLp)bH&Fi5))nol8mbKx1WBDOSF^*;LcQJ*)sZRzT<_$vykhNAfI-8vwLa(Qz-wa^_'
        b'gI4Xe?u_H9dE$DS%I6Kk>qE2tCgFkK!E7c&u^E=&1I1EP(LYhw4Zg>^lJXl#XQW>*_&I+1SxPvMwV|u<7Ea(71KI$+rlLA<w'
        b'm)^J|Ev9oM8XM);MKh5UI{=3hBQ5OrmL<bdc8i8xTW&Kv`N#t3aN225OdB=4CyVV)juQ1WsBv62-A+*C8g_Fo&~BJcHbwnz!'
        b'8JY$TbZN3}0b$FnwS+Hr{-=IiS19*-}6-pnM5#c~h-;a<w3jLIZKHr6{N5|rO}JK)j&MOZ*n20MC`dM|$CO6rM7&R~PX{Vc{'
        b'7g_!(A%q!!+Scvx*eFg|m995x?#M@H-#bIbV2?X8h;;AKAMvXoblc%so;k!-;a<Z_r4}EoK<lK7aJy@Xsf%uzM5Zre2#n)+s'
        b'*VY?s{>NO7#zM&Us@{)SqY#dj-c%OW#y+uj9GSh+;p@w{;{QJ<h>f;-3k-KT8ZwxPOO~*M7GO$I?LgSR7l=hzZ%)3O#*YO}4'
        b'u{?Nx(c_aT-scVi(PQ_7V7J@Ha7_d(zfQlpmHLJz`Fw)w=6XIO5ky!)Re(emre#rEt(|@#qJ{piIis9X&6bt+2O8kZ!-(SaA'
        b'fEU-zjN#d+ecdN9^72Z(KMaUuTToUQXbZ8s!&dEq^OB6xbJd5jG_p1okOV{T3=Zt;9l7I^8Wp!9f=rD{e*1ae>yayDu!262O'
        b'KU$D=e~lAO~0+wS+>15yY}3rfGRKn@h9C0oBW>2Ji$(TKsbP2~g&N%Mr^GaAl{OP-hTPD>P{VDG}w<{*Nu@t~mPCHC-N!m(='
        b'WHg1e@<%RmNB3IOQ)MR_H1itvy=;hgIal{}=A#KF;TOqJUZmqgY5zc#~|KQza!=((8gjTq<Mk>*8;bFF&C$p3=?BXqpuQoh}'
        b'hn+gxZn<d5Grsan94g_>P^I8PeJjUvTaL(r^Tg5B30JrnqzK6=`f)Cn49x68%U(F23Bh%NTVDJ#Bu2s4zKw-#6^eL_ThuGli'
        b'g;@hv7Y|+pRa_q^q7W-o?UWrl8S#hX6SETT{j1F?tXI2S*=zO_iyqL>*#t<#nQp+&JA9@N8m)8Ba3)suTYrA#>h2TNC;xFlu'
        b'K2;hWRuW(&)r-a|&zZ_k<H6245ZBrAWE)J~3-{w-!5lI6ZxL9IsuSt9WK_2VgNCZD)>~g8>XOComsV*KwoZ>5gQ{^@&;?IHB'
        b'%J1KWK~1|#qDmJh}ntG00CP3l*AZmnG<4jC0iN?iM1GuSo^bJrqw1qwsku+eDQW!rZIqa(!LRmVfRih|4UY`sW3k-Z4B<?Bj'
        b'hRwjxu+RkN)E)F=a42(yzl#JCq%8g`-E>m%LT=xiK1epB39M-&%1S73^-YE3k{?F)#Uso`Jr`P3+KXc~cz%i}%GNKx(3t8N<'
        b'`5aFd73-oVn+Mcgt}Lb-<2b%Y6W@FME;MVdwg8K%mdONj5v<W&{V*ZK_(d$!k9}O;L@;~~dq`-kl^aJ48m;nx>*@X&5f*Oep'
        b'mqzZgXH+;`1w}cH}&Y)IvEkl-_Y<~TUX9sY$`Oy_?J2Awq9wI1f!C_V~5<YEBnM}z?im$a8-_NqhjNI@)y>sT~_-m+R@44V;'
        b'8EMB%xA%d77Q`wwY=EFIIizseV^Z#-Pfr!NFvQp1+$m_g2-yh6ilic&^Wdz^o|FjV%88qE_;qMYSWbDL)u=V7u|U{qE`(29s'
        b'$^55x>pSWI-;ZH<E=-mqX_$nvjEwz%}tgzu5#cCHMPkqk0h_X_;s#hb6B5_mAK;vd4kx-{$_GqL?{=_LviD{Tq=dc5}x)*n{'
        b'0tH>wG`LL(*f*ctt#%cK~Z@+%}!?xODzdr(NWZ$?xmz(u2p}n@!TYO02iRKEV4R~|v+9s!0_hA;4g5~R&!;^{}Am%o<YZaFv'
        b'^ZKoJ76sLRxHf6Lc!G;*ji~!h839(mmE^3&X)xcWV9}cD*jY&8A8M>Z*vlw0GsH1Xp2xUepI2frq&aW1u{y{ud7Rsy;KulPW'
        b'bU3*Ed}PBI3d+pGG&beVmvX6yc6qgJeP|}S+uE}799wq!k%lvw<Sba2!9@y-zzVXnipikX|Qi??^}QC_4rNxykbVmSUVP-ye'
        b'KL6;`(9+cW2TK2^Ibf20p*^bJ4T(g#@O|vALa@6C@54$};a$PAZH;2lT$5DSF06zzMs8bm`sw*jC+~zwOos8Y@QpdFIT~x>F'
        b'8*dRXz0H9zHSjtkt|5yo+zT?eyeSMrMe3{GU3=D5Mlgrv{oO9Bs9mU4iepx8v58x0P&Y|7p$%g*2wh|fIBmMKQymQ>E{_p)('
        b'f<e+vUTbkVu8yBagCBHSM;_l|<^BaD5h_X2L_89j!f;GA#EwPCP9_O{s-PcAqCO1{s<PDk51ZV!F$^|FP!E0ikDlS?6M1)0c'
        b'4f;~0fb$-z3zT!eGhz|iqRw`90vE5myVy#EGmUu`C2B>d7>f!i0bw7NIkB{T)a&b)mWVS*l`4_*Tt!=A28=Z-dA&K8ihZWyS'
        b'1%5Z_`{P+_I$rWok7D1s%ub?^&=_^L*L%uCv^r5``g-|l<t#2v%vU|?B4b(bL0<L)o!<G^jFiKMLb%vVU<3GAt*;Hw2bs5S2'
        b'E+*n>emJ2G23)Pwv5ix<U~MAKLA{_11b^0cWm#yDmYnc<<*^*<GwZbn^0sSF{(SKdAEeVQ3j3@E-Tp53!rsjTwH2n$BjjuN5'
        b'NT)AnSBbN>WZmHL<|Ph)U1NQI~sr@rC<6{iaIS1Eo?*vCY2S;NIA!Tjy(1~boLD#K~%?Mh0regGA=C5xGy6}yk!r1x^A1l-t'
        b';B};X<Iq!ba#w*TWG^J#0Wqpq%KL5b>WYz%AIWC(4g4%j3<%d69aE&WR!sP^8Dn4TsCU#2DpO+y@yQ8E%*(FJUTEU?2#owQp'
        b'moK@kOBukq{ld|^hXw&pu5znib+UoLmi3Z8?mFQ<vs^(?8BMnActOFRhu`knRI`AC5zt)o$EPs&s`hRvd4|HQ$9;F$b;{4(C'
        b'>iT=3Yyz!Ts3AyA+68F5e24{nYCm1TYt~_IyZxlV1kM6b$*MeSa|2b?RWT<_%L^uqNjtXs3aq>xkjSl=4BNryz9MimHPo1No'
        b'+_T+s8R+Mc}9tJ?5Ln^q#N)#E$LzPGyZ)PK6z}J;?Aiig<?2HXAn8a2pHHK!L?jsdkHnDE4wa$eCtfLc={*>kf0Y(OISx?)0'
        b'ClMZ*dAqo1T}DiD8js98`kkBmK)Dok1Xm&NJW<8qMP)zxB~@R|pvHrw1=DOjiARr0Zh&vd*!lTG@-Qejd_z(7QHmkSMNhb6G'
        b'PWbdKk9I8{SHEmb{TMzHpzV6XAS*%@ev%IO<P71HU5;c3SlX-KRUt(U@r(OKm!>6}}y+HzS!1)^o(h~yc5LAA&XjvBq8QL~C'
        b'ZTfX+aZWuIA^Z@pjyiYZuF`ZA!#m1t>i9e}Cjv*%zO7s~6eNNTZb-L!mn#sM(fvAl=(jQr=Qdi1zkd`ckJC}<E<cY%A<REN@'
        b'1@jdWuaO8)HyZX9oLk^1*;z{cy#_+08IQN6HuGuK0|Yivrc|#uTO@)qhdvqQ4h)vdp=m3WDw3@!8L3BNrrdz9izMyofY%`eb'
        b'%tC%^<?>JAsp>jHmP;EFHr#?iAT*&zq)yBNbL`Ns?=QLxn?MuXyrxb^MhELTy|l#rN-!#MZ$c`_#|3Q2t6#|3<vL(E2y63yU'
        b'=Wh6NVh7H4T648du$;S1|kpJ$LD;nB6bUzWW7OT3#!bc1`R?b<mPAl$7g!$sYr0r<UB_=E0ND=uc;$bk6hv68{;oYjx+Jw+~'
        b'AN$;+@)dfL+vdDJcGh8fv!P@p%f52Ky`DGg&@3x?pOH^B1{7L;Z4li5!FBT5}Igm6SQM&`DT>U3Zm7|Tyglco<-Kt2;K(X$4'
        b'=z3Z(6*m~X&P`rEA@Ub2*m&AhZp*%A%y#P8LFfD{)l8`2=QXtvl>dd&psEO;B=A;^A6Msz#BTc=l>VJfIcWjHSV1s8zqmqh3'
        b'u}TE4I)(>vnEJeZDb?3vQPq-$^C3wpMI!o28ksvf}aK6=U`>6p(*R#FiZAqFHR5PVL6t5b&eYCj{r)@Z5Nr*8cYY2c&vYlB8'
        b'BZMYYT}_Vt;hc``)eXbe4ii`}Mkjn8{tU8_o4%50B9Q28P?F_DH6@Ur)uIH&$?+FBD<^d6@)FKi+o_vG#Q{^J1c15Z7m?8tV'
        b'0<xp+-tx|PAnm4-7&xGF@u#@)S(KFcb?tnhSrWy>F3R#l}#+H$sB?{ur*D+QKwvC<9f!MlAGMM_o>w}dBsZ#*MI;Em0{qdrK'
        b'x5e!``U0sg7yU!4~@aNTrqg{{Z{h_IM%AJ7Y%O~18cW%>TrFJK;H9Vs;Q`mJKo?3JMNSEgdioDp1k~-&EBD0Sk`TAUmpeX~V'
        b'E%q?`p!tP{?M0-s&t_a_<%^p7aJ7+x36Qql;WP7N3}1u&*R4wMsBe+MX2qaDM*UKaW&4%7_7ON>xcIE6l>!gQ-p|^#;ff-*S'
        b'06Uoe9-X^$NW*99l^>(<O_LTCXis9v=RgSs#bn1jX#Nv7&}H%-@XI*;GK8i%2!DoS-S9o;)<1Y*46zZ^H0%ms<co|-o`!Vm`'
        b'!fJ$`bP*+gWY8^t)!1Su;~7QjM1RSI-48nU?Tir!Ww`-sbFSlZJUMJcf#RdgL(sXnOUYX$uN2=~e3bH8g2}cm0@e^KG9o`7~'
        b';59CzB)FUL7Wslh!5d1!c-2-j8X#2N>dUh&^)5+uxehmX?qC=TB^sPEPzUP#69xd&o;<KJ+x<jT4IjRSNRC6u3d+zmM7``54'
        b'jR;rwMaODVZh@B@t4qsz-A!PAeejF#;^*U`kne6j8J}BMbq0Yx@{++n{Y7zD*VpuAyUvY32P`X9zdX6i(<}6c+<L4JHon_Rn'
        b'7?Z}zhDnUaM21J#?=*kKvSr=vzU5TbsPMqW+XNody!&0^j7t+v&NGtO8T|wO6^kj5ZXVL-z}=dS15sjBf~93xxgS%OQ1o{<-'
        b'Js%UPyFuGD;n}cjm*@;)3L4CeMj$ppJ_H7<~iG%#?SB}?7x<6|B*8{=HVdwn%unK@f7BZIcu3|-z=csSKdpxO-VhU$2cMNBa'
        b'eY_ef1t4p$D5Iv44W+mT!ixbUb*si#DNi$_NY_qdl(}MT3Wdce#VV;0z2i>y;jhx)wlS1xi$juc~Y*^Ja0&^!gldovx*rR{C'
        b'5noLW8lXwG>#QC3o(EMWZW&)ojxdow1TAGs>tRLCg^9$S3AwiZ<|Pl~&m^T3P1#+R#l?$G!YFgJDlqRjqBx;Vw+<}>l2baC7'
        b'uQj(TGV8MxdHa2ut($$KgWi5BMuKRhMYeM@TOf?f?Y~QP}Ao*2uB!N4Qg*0XEs`kh32Lk=ie*b(L+t(<u$0)WGvBXYmKhHB@'
        b'_-%LF`Xz4tLvrO_X;cl~8q>yo>Xpfd*~|b(y*(qfc$K~uOSJfF3#2n<JQG%3@BO07%?DzR&0=@MkFs>#hgbm>fm!|(-{HDis'
        b'bqp1EYyboVcVt%33?K>Sr1J9g@G39(?ocuGX5+uXV1O;<_1t%t!Tk$dNd0p*FwQvsOm{C6j-genE&2(#+n&UVvTmY9xgyQs;'
        b'u_WSsy1urj*EDFJZZvV0`{Pkak3)E}6g_3(`0exO5~K*8J9CI|A-+Ah4IFQ`eC>q-bYCC~U7EqGDTzKpCHT-<Gh{$e(%|IWj'
        b'o&y7vd(+3i#}F%Tez<CVKIYa`isaMPiYHz}?)1fy{Bv;20eJQoaoym$6+yT6%5OH3pdza_Qzap+f7oWhQWH{VVa4+Xs4Q*@o'
        b'`u}{`m8<o0!Wiwlk(|zO5g}%DTK8u)Qr^e5eZLnFx0`d$hl*ZW>LzN}EH#PBy|8CbeYLT4y*Bk#YpNo1|G2TXh8_h{Cxldq='
        b'*Jb(suVShHK5%Ba%PeDHN{#y0U^nyBD|k8IzGWZa#c<oy;cDq)0US3ReN?gkcp3JWYI$CyYQ~Q*@{T#%oExFy!ehF7o2r^x@'
        b'v9T7COYmai_QSCZpiDP*@f`H-2n5r;CTc-@9l8xV73JJj5kHLW`{Y%#&dwR182H~&ud0z*r=i0wdIS6StfZPndoaj3OHs3I`'
        b'v-@^16p;GxNiyrZk(x6~3Ia;v6{|c4zk(!h%B)d+e%ispFSlwL;LbtN!>~y!JM4Tm4LY==b{QtPh-YmcUpOI(K?TL;WdB{ob'
        b'9=k4+crhReJ3ip)|g<Y-U9$#^*-TqU>uGDqEGb-XxbpO#7IlMnx5VPC6xQ&I1BP-aR}R!bWAjV*5DzaklLJZvo!A1Q*9Yx@='
        b'voB3lH1~EGlWSv`g68NRp2TA>_rAn-Vl;!&MaRe5&kk`{t@p<r9EI~^7zSX;HcyQdjspQ^=>F9rESYN@DB1HRBkZSVEq2Z66'
        b'Q+w@rnkD{<rRKS>p<hax$|#tBEK%S~&=WcyefCK%F)c=pRgbFhQol+6t2$??6;|-f_?6&E4_vte%uPnZ=1Ye&Pv4_6SSc=v!'
        b'|zOWH?>E7VJRr<BAfa@l^=&1+YFBXTajX6&0XiyEhA|riz}^NmWj`ONQc*(zhCK%(`D(NLdOGj95eMO7M5%7iVt+w==y-NJ<'
        b'MP+M?dztB$K~JRn@q8T>W)cYR0tx(*a;rrEoy`eo@ulB33{1hpUhDJBZ$6DW6lg0pC1Ug-=w>Q^T5Pny$sisncgova;GJ{ix'
        b'Y_L)PAYzTx{Y4g3GXMU)6T8Z4`OSJ*b#iht$4+L8V<dl^%6{HKxNvAU=IR&nAy{Pt?@!}LP;qM3>mYcyH#m<!=|kKC0<rpqX'
        b'>^cmYRdpk*noT^S&?YcD*RIEDn%B129m5viej?~`DBy&R1FMX{6&X&Ba>;F6~=IBqWB=FY#1wQvF0(jlNbwdYIqq$~^Qh25J'
        b')P<{cuU=zQ%^lu5Gbj{BdZKyTGd35eKP39+K`}@5adS91@%s+}lfSt%MIl3a+Q)lM;Q!XQ{xd;iIUSBL{eC*0>U6ss^nBGfX'
        b'q(q}L8Mv*f79l!IKnBe%E$<5HF##yQA>b(lh(Z61MYZ2XFwqF`Y~}9No-b`vql;73bOk;#BSP&Z8nap-@oOHaQn-7YS$RYHJ'
        b'Ps)DBJoU>LwNU3+gU$1u{M<YN`Y%^$X6Tt6%3X>3*w7^AiH)twZ5M%Q?XCyfksxzJ!&hrS$7h5KKz@xac3#DN>fLH9YX$EM*'
        b'm|QucqM-;7Z+5(t01$ak9iqMiVBTHUu=9!O!e9}Y{&sbC!X{{HO|<pl(2>|AR2PQevtm#7Dg=GqcC6y=D0I$81@sII#;zwPd'
        b'xRoN0b;Pu$^HrqB_>$f)3<?1iMogLpcJUIUhGuYm|>Dl_vN*`7c>bYvWC}K&H6tRo01TJ3am%PaS-U1xHP)vPD`?){1ejT@S'
        b'#OK`&Tq`Azd&k9x%4}0=vFOXs$k08j{(~A5Xm_M==~7lPDs^hh(!Um?9QHqAH+S>JqeY_n`KQm%0I|wie`@ngq`_|qJXrFBX'
        b'r}MMEc02_DBEq1;%IRqjHw?y;l{!d`vtItJ9U-RsFTc$N!<s{?0z{P-^c`-LhH7%5Z~zf78uR|VXu38r;DujP;ka6ZvPFFAB'
        b'mahhiQ$uOQlpzXVs(rwsLrS;rOR;+Y6GjMaO^r0H40oToR*w6oKT1^J}HeqH+DyjfDjbWZXr+R}OPd<qOS1vgX_s;QRXnHzQ'
        b'kORgXi)m?!0L9>r2-e^`n+a+$Z-mtaWtC2saaXBQE(T#9MWAD24yN~rB^kLzs1j))%*I~_O&VY#h#CrqAhq+`7J(Xk&r2gqG'
        b'-*=@XjN5fyC7=vE*ukBu?g;KDB$ywRKdp?vIngY8zo}^aESNOs4P|@HFSr@GNHLv%=JS*DFE@ld*SS^pEy;Pjp<<istWv39F'
        b'R}Ff){Iw-!|8f1r=wt+eA3e^qNgK7AgY%5tt(?QQN8{mr$-&h<(~Ma_s&D0`3vb`wMBs<7t6M+axyykQqPQeZDhLz6{vq{};'
        b'?5GBHZrJR8oq!Ax&LH0@9UAlmf|tl29QRXMJwH^suQ6$8|LG4PJT_V!d$Iq7z$Uc<4H2vPUFM(cV7ytiPq-9eZPF^2e=F8gR'
        b'S8C`}3~~|L@GwcD{|$;$k9YpLK85`rqaIkEr_pDoy<#zk<Yam%OU+^RoiO+1~J1M*N56{-vqE2EV`gD7MO09Pae!n-#DA;#t'
        b'7$ea=s|$Zb~i`x}^^)tN1ECv=JbFR=fR)y>ypUS5k!DE|h(zw(~ZhLv}A3$ETznT0mf5WAAM5C@J0k-li(sh{}#+=7k7U&~a'
        b'rnI4gk%C8w=!>v1T<mI2AXH{`#x`=e%A8%<tIjFdQN7e1=y2bPV|J13*vaZC2>G#tA3U>H|RpQg-k($`F?zLgl*1H3<Dpjl='
        b'94qNyYMwylfzt%GzJHq-=Zni{t-4r7p*ew@>e=ir|J=wk^ESXA-8w@51PmAc@%=BB7%Kt8x;e&IttL-~z<tjglM3FgbBC7cv'
        b'C@#wydb;nhx>|v(HW5feFN`!MWPI5fG|E)c=p{pZ#t~X;90(Y*~(dOJLKq#WES1<AfQ<MpAr`baVSlZxUQAG;jacs>lli}rb'
        b'dfWXO)bYGAs~TU&69lZI#k*{1J0@!=EKzyHoyGIQ?HVeEW8K>J|q(P7rqKvwOFFF+}~6v1u<qkJF@g6vJ4ZBxXx|-ZS6M2(a'
        b'*%avAx9Cx|~=ja3i}H#9rsJ@3VPyh}~t+<Y@mSrDd5Ph8;a$0$M9K=zq_KdW5SO6LXa6aDhM^c)3M2x*_ImGyZU?)!Z@cafY'
        b'k!j>g5A4RUH$>FH}bWxR^E>zae*W0n;`=4wveBz@y>!b0szymSMShcKexmnJD&%Epqy>YgYbCyN6Rf~+><xDAf!f;E@r%OAR'
        b'!#&Ak35n6gtT!Hhid73xpj6#=YjBi4BPBMiyi!nNEd{SN3UPWdUcfyI$aq>J`PaL4E&MT$=W1Y_GViSF@7f<_F;$TQGcP;f3'
        b'`6Pu3YqWvvvQ!8BRQ|{4^922sxnDC%)^)v@i-ds`<xJg-UrGrGb_XG7I#8*?6Wu-Y|9(Bb$2J6`cpOXS(rVaf(w=@jZG)MCG'
        b'g1V#)^%HR&ZgtvX>{K&v$a*h$f-X(|z((Tv8UnI8&jy5R1NSyX{vjwTf9Z61BJ&cNRCSj*Fg3p5U5gQuhw_`#v@OR4g%VRJF'
        b'dm-T;njH>-|pSD)1e8Zp%K)CpY|FjF$Zxjhd2-u&?ltS>Su(wtJqjt6&KGrEw)W`#eVn0S#?m%AM6U07+Pzd&=0)lf@#JGO>'
        b'`6(`T8jvu|F_P+(AKg}{$fu{ZYD>(vZYFE159J1EK5@{1hmfLnyShC<G-+nFTw_KF%qn}<CG6$ACcMl)M_^{<`f!3Tr?2)|}'
        b'IG^rah<ClcbSd}(EePIAC7eEdpdBaNSbMhUSeFRyi(*?olq9o*`MLb_9F=iwu|U>YIjU6&@8WGgX<#;20&_~+=tLFr^I&W1n'
        b'$ji9OAwHQ5#?G9RP&U&MEL;P76QvnE6`cfi{4k$VPHtxqjfU@t8@(>-nhwuD(d+roOPk)`u57_<rFBtDHgS|gANhroYgH_Fj'
        b'5#6wb7UZ8BLP=7a%%>R|s#5)dM8<Vqf27DmwpA=VQJCQrq<U;2Z>#BVtA}Gz3}~RF1BB$O*}%f-jtYVldE^RI?~1(29PG-c)'
        b'6JgS;P}ggB3J(U)QboK5+BWnv)}TKX2cFH%#1(H_BG(<%b`zv!IRP2@qT!6|D5HX^ymkmEu$B&a?xI5q~AZ3{CZ$cw*nymmZ'
        b'w2?Lw=#hca>WU!vgxp-iL0)CZEQ^zt1;NAJ{%vVk->FqM6lj;nRG>Y<Tb0$E#?>_ILBZ4R+*Iwm$HDn$5W>RE;QE5=k5otcO'
        b'J0T!--6@zzXwFExzzK?PO>G?c2^f{?x@G82hmP1Q!s?-Ps1)zITdXDy`I_x@=ZY9mvQ4_0ev}3lxmU_cJvfp1C@R|~3rR)08'
        b'AQ1T99A!NjBq7@ZLP`XlJy+Outn@jgE4ZqF+ZJ}28yDp>$ICVp}RLctY;%e1uqwJ?p^?r;#C{A*<)nS*5Ubs1LRs>l{S`AFo'
        b'`+1uuYpl_fDfdY@w*fuwh;^B0=g$t1lBMvU+t+)_O>3x;~L|j|QD36A>q4=^*j>S&;dA0l4R7vf1VV4f5`(nt8J!lv)sUMI;'
        b'6}|8rv0UK*($fqZf`I}i17e_M(S6iaOBRP<?|#*;<Qf!(vHP%xJOvxi2fI5!bYtF2p;DCoSAci9RbNW0KAx>r&cGNx*u><K4'
        b'e%%(ljubCe?ULw+}1j(PJgq?~s$@}hk-6%kSuH%HQgct>}-M^#rI}Hp(FIHBMilYRYupLzy67CKOzCVlT{M!!OtU~3M3*KJO'
        b'B_a0h3@C4fLkpVh1<z1G^1<S}Rc-{NoNTq|jliHkyzxcjCVrH9F{VQ^1(itikIGWuG2@GF&{1~iKdp6D$&!E!DHrc>6AJ1y_'
        b'13({4Hi_fmw6(hVDC^N_R3on_!o=wy%|TqcK^+~A4fTuH%;xbqM<rDe;LDU6#HSIZf7<!-n8H_k226)YrlDXkwZZ{PriR}0Y'
        b'*x)DK{5$z;H=gX{gg`=xm8Fxxbl?A|pbB6%vrM7x!Cn40`=%({E@J;6r;-AAORB9B)2~oLh|Sw-ee&+)#0Cjoey0Bz9}Q=R*'
        b'eU+SB^w(@lSnc&$?QI6w$e8F#$L#%O?k?%(<8B!TpcGpYg+IQOu(O!yE8583uTm4)H0@13-{s9+I$?3y_u(3tS2zL$?dr7%V'
        b'JgcX&f2(wMzin~e9Fq7Zh8c(2Kf+^cAY*4_7^~TnV0Bu-$Fnc2nm0!9@x93Kssm4)@#UZ-tQ<7h%2y%3eytr-&^V+B4JGT<Z'
        b'FVRlueIjr#=cJT0@j-c9(l(+2p@gUUf?3iC#U*;^AY{XKtEgt<e{YN;9^Z?4p9x8&hpuz322@w@PC`bH`Rlv1i~US!dUT0C0'
        b'TXZhx=O+*5a^azKafB$PguNhB|ErJX><?7EkjAAib&j+gz0V^2|?hP>RUQa?xMhW`i(nFC@`pTs(NSyllxstnN1Wy#7U>668'
        b';=0XveeaO7f7mj_;f`vi?xK+vp9#(c{6vLuilG4s;+MWuLIlIAsT_KNdfvy`h4};l%QjF%-}c+J7Xen**XWB5!_)q(GjD!r8'
        b's?6y(EUt14BEB)_*Aa_gbB9HP<>FbvPLKRR)Wf=(1~EN!=k*p|iCUHKS&mKK?lqyz?D)?0qV9MBt2I4QS@^v;dXe&^Lvp{H='
        b'$;qU(tC}=WMYfCCrSQeLAsF9Dt>;BUD<ur0GiOVhxQ^53c*ZrtgDoi+ZIYg&x!{>`5UoZPH_oT(n>g{y$DA7^vO98z@#yfc}'
        b'F~p%N7v?{iV!+?_;JOGWGTd-`nU^)3l`(ACAw|GFMS~qxp%mnLQ)sulDi~Iqg-+Xu18sLvK5Als@NwtIhi}nQwt7xWuOfQ9y'
        b'*%Pn2pDfk|F~=ypel#72#F-njr)?2t*i{$*#?Of-30P?V$%xtMX9Ia*jm;g(^m5#^BPn+T@g#})D<S-ua7=v0K2l}&PhWKFj'
        b'TKwvdxkLY#;cJ6-g+f>@B|yhRHpcSU)m!f(pY=>z#Dm5$aBeHO$(}WSZz#CDPDzQsuegZIV>)d+xsciXf@vy1LRl<a4zyH{u'
        b'>hHrkkcA_I?OC0Ew7Cgi{PdvK2;=sSmU9`hiO{q=59<85RN8(Aczj`CDg(e6Pwp-|1`eG|cvO7E3x-qRt=;dtO{V}6w8TA>-'
        b'T2-;GbUi4h2LXG8z-y6t>U2Clw7ZX7;jOFX?(RBpy&u2T77|aKcS5CF<okK-Qg;J^2h%`&+k@XndlyM$YCwZql&9drb7|Jt$'
        b'zj(wAV!7=t28{^VrlxZ3_Y@y0I5wBEzz=?Xy|m%hRXXrr_A63N6a%(S+YZqhNmR}kZzZu9CKqw_%1YCb4MT2G&T(*D8kzX>t'
        b'{Qn(L*|k#G;EA0g$I+e2y{gAgqrLMIIAM^YkmtIrOz+oldy$Bmw+jGZz>Xes<N<YJM^tco=yQO=w6jhKVplK2LG#h@03wnIj'
        b'SiaN7G-OBX#B@$;TIdEW8b>GC###Ip?CZ4tnGC8z`;(de=9NKp)3>8`Y9wU9eQkyyxuDqT^UD<V8X4nU|Jn&H?*2V}4IX1bI'
        b'Vy%2r-+M%~}1JQArWf~z9w_6E>9{L=Yxm^qjk-nw$iLKKYF#p7FP1bEE75yf2Ph^cW=E-M6Sd+t4!c3ucO2UW$)%?Y%z{xV&'
        b'?15He2@pS;wI5NJqR~^z1rXQ<qpn$NIn2GKrl>|9<Y>P2FBrMC)+-lDOKe=TasVNAO&V0JUN!}zb&(lZrh%l0!cy#rM7Aidb'
        b'`dXY8sO>m4P|2V|D(yj##(4tt<T>4vtU1uA;I5}{*F)WSUl_k6AiZO*=NNlo@`!%sl`9ma@ua!@f;hU@b}+>%7qxdkO<a@-9'
        b'p#;;{C3eHqh_;!5(k0S>L$p)sem}fz=n;@o<PwE^PL>wq{kYk{+NVe+L^X0>rmz~yH%`-KHL(1eglm0&JoPGPJ!$fr_!?BWg'
        b't&lTPwJbf<AASNRP}xW&<ViTiAgzxq7O12&0cn)BBEPp`=SIT1h1RJ;U7=T%@4dp#+7>1j^Ao*i96ps<`U$W+_O2bWJ3dbmX'
        b'+^H#hfOp#$DC$ZmU_f}-x2zo}z~@^RzrussMue~z|3A{~Uc2W^@cCIH$S+;2Pd6+zM^?we;LY2cA*V(XD854M|nZ<!sSpo+4'
        b'z53byB@1G}>J{~ISSDd6C5J5K=@l-QzLc&V<DOV{`kem>?vw3+Jc(|?RaT1Ne9&S$q6K{~zHvPzQ!10MP()M_o`oI!=RBf!{'
        b'huD#{%=ojX7g6}02lvFX=@|myD+17@!t&4i1R%hp`{S89In><{Qt1_lJocVBm3#;t8tNE*@(n2O4_rU5NrMxyLGP+KDUfR|G'
        b'WFD60UX5xT{fOrioC)GTvX?P>kqZW8YdcL5A~@POL9SuEM8KSV+*-FSI5RBNuqTZxSeR|0;^8+$_!i;g4hkbb}Cwe$V1eLFK'
        b';u`=<r-mA!OVbGnB?4eN`d*kc2RlitW2>aSx+9iBIF+J`fX|#i1$3$r9_EToD}!ziYW=pG-!uhzfabb|^hqu8Bzv-@fOIN$o'
        b'N+7$j!PKMbJ&4o%M0ZJ<LELCduk<zj05pfIZ!%%fh-GGDmlH2$nvhl(clUM}Bn3C1A`&l~m;@cHS(w#HlvbX%|Va|>obeGeB'
        b'~S+oEeR!JDy#08Q?L+r_^hzz58E(ZwGh(d#^b}Fh@&fz+(hNU0pB!8DaMu5AtkOX(9B<PCw>Mft9GjCew@PG>~x@2pfl7`B!'
        b'Zd=-oVC_rmpu08%j0oty{lrhf2NzQ1+(_*~cYgl5$Qz}oho1J-hJFbNyLHzE04sM9k~cX~zxM@phvgu0f7AU=ehoC~5wxd+2'
        b'46Uvt>Qjlq*`=8hx0b1mxL)t?xP?{8Ct;lL!@{}KgV!J+tiBg%Wg+`69qSp9e{{n^Z0RVQPAGhcwMrOf~KprYev?gbsC~{tz'
        b'zhRu~h3Rqe0})(~Cpo5K|EhC?2FjR;O}utTP1+mn29zmeT1KcDnkOFwEabKVnD9>z;u0MO^UyU6h$CjSKKU%W|(@B2eLB#vr'
        b'!~$n<rszEDGfxX5P>Wa<yJhJ@<17ngzYi^e#`GCFDXNZHM~MyP(uuU5GYdeesX3|mv6B)I>??+O|$LUuy8!x0FF+zB3gP65}'
        b'C7v{ZcY==B9mpeT9807ZmT0Y?;kb7L_gqSkw3$5*~F9(si-wr<%CqP(p{e~W`S185)qRyI?|49UZJudH2e*ptI(mO191VPL)'
        b'>s0JgRj62H*^$}_pvLylFqMnc>uHN({Hx%X?Xs0ub!kxbT;1T?CklKnKNY$(g#fkGi}(7R$vZ2C9yuTj9%U^XuI&RTzvt*U<'
        b'jzzW-OgpZ*%6|MUaN406UjbYugECNy+QWVuaD%fgMzpCNJhC(w&v2tHu8AEkDXvZ$6LwcWfcU7u4zABA4oyJzPqI)6JV5?IO'
        b'6()f&$zILj4&?e{h%T83f$dp42%+3PRLKO0(Wc24F^fzswUVyx++gPo)s3R9-6f_5+AFWiL7CE`ow&w%pbcBExKSaol=jkSH'
        b'*gzXIhhx#^j^5n|v&>Qa9Kh4d<%599(-`G&pI9ORA&zgr%b&yL)681p}qQ`K0%BufkVga-44Q=m|KErlObQ8E2<#{v;3h2mp'
        b'YlS=3#U$A%-7t~tB?hqigNcfdgveE3Q?V;L%2vQ*qEs@;lMMbsJ+}GF_!rG5P+c?_-{!IizIu5(!kPi>H=Wj6!CQ!|;t(yuq'
        b'z<ZuXOW-D%e5EBtR~*^PBre+-1{C!n&*DoA_|+G+Y+REJn*v|1t16Hxed-{4gCi)9RcOrrNQXGyRq9J}2&62pv1`jBq_B97j'
        b'?PjL*6rz)UqV3M(dK^V2^wT6x^=H=75uL>09(yg^Ct{aSTx^jmJP?qR5`+*wglCW6$pIC5F}qPpiZt!oa=7ijuDJRgKw~pB_'
        b'Yw|fEXJ$h%C@Cqm#<6YQ+bgchYE=epI;GW>jCAPaB*I8u#jW6OUu^xHjsPqXv54^K-eEAQ^xcs3f+Ukdn$H?)fiCh_4-fc;*'
        b'ZZVkL%uIv*oYYS?9VH4*03wryKiK@%mMuaiQ9_v}7y5j(h`<*LE3V0aeltGLzb5RTZiZA<o0p<*d9Xt<UExmr%q4c7>S-rp!'
        b'V1jw|vst%^$giMn)<pv^;a$bDSTu3;gMQm#jP-?4RUUTAuj=BD8Rw@xlZ7TbjsTJzbO3eF6fidx-pcj4=pxoJ!f7qBGTu*;i'
        b'?XsXC1raOh3_Uo+`Ftd2;3CBJB)q#eL_z(@Z2giQ=*V8vlBbTSDtXo8J7n5Ld*dE@G!Q8V6y3<HgI}InS5Jx1P|c9_*QX|E&'
        b'#8;*odT#zZufW~f#SlSOqZ-7L#W!5bxkA@K8VYkkcIcWKYT~;BB=7*)v9xg0vSInM>f1BAhvtwKs(7r*m&w(k~T&gx8@xX%Y'
        b'sxN!@{NzVYEu9rd-1dxLXR1%EAa}^X}6=sD)wr?O@tFR{`X>WmltD0&qG+41Cx|I-zgW$-HH%sHJJNOG_Dg6uPq;Ge{N9_wM'
        b'IaRRX;EuXEY`Aalu`)eTEI5o6M+h_W884lh0P@)-r}D=!~HT4YG#%wTA6DWTAlUo)~C5&T&5Q#AnHJiI#m$qF(W{*y4p=MN!'
        b'ww^1Hvkq?o2d)3)2l%Tm)@Wu+HwIuY;ggqqrIc{;$=0JJMPkKJRMdyD{AA2|l-P~+zykQG^%-iqa>j@dTr2|}A{;-yxk<@sX'
        b'0tP#><9K#ZpyzV$*7Y?s=r(<9u|ON4Q3Wg(Y>#3WN=tL=fk$2E`vE;V)GdAzZz%vsb-~pm2Y7)q-0R3vQFf-{I26t055JN}z'
        b'x9*3RqF9mYMgx(sPK!pOtqr?HxFe7x`u<c8q746njyhW9`)Xd*%Kh$ePv+7Ajv5njDksTD6qK2x2%i`87+FwDcWSx62JJMzG'
        b'NNnr@ps!Q)b3hJhA)-2O54tzceQX9*YZ8LUd@T-No}d=7jgXvftU<l*pt1Ppf+3-<ywyJepf9MEm#ZzDW(GXI{wo<MX#g!~d'
        b'qp^shWwS9U^j={l24@+4&SDmA5yY4|q%Q9<Ylv#BsyMftDc$k1>F|C-}4kuI?TgsAYVis34U7_iItR?f*QRFJ4=j9s>sL-Fg'
        b'l!l!GYyH1_RNFmVEe7@0NB*DKk-jQ(!UMt+}{!XgzzPs&FK6jC{_z$6|CE)Dj-qI9CMf8G0B@St*=5Ty!%LJ<XP&n^{A_T-A'
        b'C=oPU2D$dy9K{z27%RU0^kgUje*2zZ`ZOd8_e7mMQ_X4Qd11V~LQ0UfYYFAVBLcW@eG(EP$+95T!cK*k6o8W-OqxNX$bD=uY'
        b'7UZ)lm4WDQ0@FcA8|u6+Oox)J5%V9`}oIy!HODD*TP?%|GhI(yl?!w-X88%*ku$h<VS)^&M_biu2QKJ@@E;$8r|-Km+OJH`S'
        b'G~TQ38cZE??|-0R=TbX}%!{LH}4~^X+25sLCT+Hkmkf=A;~2B?3MU(Q`H}Br{e{&qaogG<t=8hMhb}rkvP~)Ce?vK~S{q6>>'
        b'H&6Pn)+?VX;{uhx<I;bVt;JHFGIH_WQqvI>oT5jNOa477r<{MRouk^Pgva&3LE&gN>H8$*TA{HSQDodgJ8^M1rfCG*%<x{V?'
        b'(pzLY%&}}b)4AzZl9uh;bBiWPtxFOr6cQR3f6wm1Lmu<!f#w-P6ox|v8PJwEKi6CTLz1W}9OhCpR+3V7DIvJLi<t*Ky1Fk08'
        b'Cdq*`WO-!Ilr#+#3tr32Urd0Pj!%G~oH(-Z*>jaYl+3SJo5?$o8QDpteV;rL@GI<fsm`MypTYjS`yEh$WyfHdBy@TYkIr4nh'
        b'4Qik7IxeKiQf-5_$()2IxAAt=N1)Nh+R{=UJtI1m+riEKma7zl<rmmLSMI4rC(SKW(C^8rk7=r<LJI!*5W`r$iwq(4FQ)_7D'
        b'$}rW1x+Um1o9ih~2B^l&>bzv$ZmjlmwselDmY>D5z<S|D*~(3ZHtw?J|h$=QviB%m>?f%T^oQqkw<ZI*+d}G0J;l>LzXt9!X'
        b'K_vu_iS73_Y*Oqq%zRrL&C@`0k>oP`tyxk92sfj?;!a2%VrGChkE4Og?(f6W8yd-9t3O9?>Je2vxI1a!99#l=Mu;1hcM8pVu'
        b'ckPM0Rub-&kSczLstf8V#%j$@&HqdFc-s7DQ74+Ime}pe0P*cn!c3n}>O%74Je1$-5$B!3{=b{RVsd=0bDvsW@c|SK&oG1><'
        b'euM&=%odjIL)O9(zj^Dx-EH$oM-V%l4o}sM*vo(vIS29Mu>jl!mTwC&0hA+thxeVNfMi8)_WctKkW<e-qkNw9Rn9lH6#~qV9'
        b'5T-wQ1*7Wq#ee{T4u>B7diARdWUU96iRvf{Cd<;FqG~;BXS6!zt1di@B$qq_8($=W~aa|*L{08U#Fvu{DsHBAEY1M`OLMQ3+'
        b'njQv+MZ@IDdTeQOZM3SaD{suV#-C5?iC~lkx)9*zEV~rGuW5QAH#_1uX0ouCzX8Ac?`0-;D?r-n$X}G#V5$#~i%RGti+9POT'
        b'sdFm`et+#pN<ZJ(L`ci%bmg7Kx1F334N^kFGGQ$|c*CX)~HnEU)Xb4uLj6>o8&?9$$#^hsD@sBMwXOTaqz2NG+f4N<Akpww*'
        b'z;7#X}Imr!ZJvDu+BLx+x9npGy6lru#T<d6nK3!eMo#S-0=g?qIxg5MdE;|&xlN98mUIqM;1iUZJKAc|4g(zYf17nN8Liej+'
        b'=6nIj+hQ#xD@C&UrH`@JzewGlWKp}3OwrVyQuWLi5-9hdh-zsUghlLjtsR12KhKH`uQEZBX46hu-e9rgiMUy`C3$O!$;o##5'
        b'T5oFhzgWO#=Ev8iOxkQe&^;EYNL>mcTasbgHeC1ou?d`b+3)6xn4p(#MgH(c8#;{{B(XI9kl9q@GQ(D{wHxJ4m$WD-2oR7k8'
        b'xn{qTRwz5p)Q#36)+WApM5-!vJpt3EOja`;w9v)0&4Ahr!~2@S!Im1e7ZsD;**g*W`Omk!d?RWVz4HSVyJ>-I<x6T)jwz_Gp'
        b'=F%K`!_#iw>^OOPpus(r*^djvkcLv@;-RMa7-$YHnwMUAgL6LAZ6?Ou7%Vy_bDRk{>RX(5<6W}LZFod%Z$f{rd52S~rzGd&e'
        b'cpoA$GiZ7KkeSycE7*62*d}iA!5h@v?pWa(+Yz*aj>z}p_P$5Y!=7fGNg5kBcqUT8!i#FMHC0ek$UP0#C`&l7wz-(w9v+HDY'
        b'Ypn=M*tTfIg$nD|IWRUxQqYx5Z8W$TStx#5RiJ}B><upd3_*u(&pYikh)nZ!^<Qj9oNDSmX7cpC<8@`+p!hxgxGv%XqXVr(;'
        b'6?-nwfAf0ksD3p?%L%~e*);a-#S=ZME!5-JZwJaLE#hyMYP&^l*yqStD_~gKxUa`TW`tG(dgjf4+#?J^Zoo|HYUi=vG8KxTs'
        b'r6a>JS3yR>Vh*@j&+aU7rM;N$F4~HE0y{@0H9>6{m^`JNTvD-)OFg&?>c0X{RXYrn~OTqv9a#9+DYJE@a8wve;$JV7GcDn+7'
        b'ME47sNwJ0EKEPX)%DA&?mF&*6kIB$zO|+k}P$?H*k(u7a@_PIV<$35Z{<*Yuf}Kyp?Mn|T(3+@71(d1s{1<3&H_l^P>2ULE}'
        b're$uMU^F<^>6|Cqt=~qQJL!RGEK7jgvEDid;8;MFfu3z*5rWp!ZpKW!KlBnvTDN{1SO>OzK;SHo(6-q?f382napUDloVbJZk'
        b'IF~60s&5u{1|9VN;w8!@3pjMEDY)e{6;&F(efC5F&~mF(D^4*$`d?0NCNmheWT}qb7s-hXbvL~WhNM`N15aPbfn<@@*5@AVC'
        b'_JE6*=h*TNK29j>E*GPZrpz%!~ouNg-4kGh?89XvS&8&WIohwcK?eTKRD`SmTxbjLY1j}xKk|!H3S8^Owy3XS8e`$6~q}Wf4'
        b')Y6Y5tPLMIK}}>$;pvlY%_Hx)(}|F_T(*lLSuG;~UPln~JpL$Bs64p<#|Ad*?p~g-yP8Nr4Eu%NJZ*vH>G$tJl0I<zYJaP1g'
        b'%c3eqjn)%+BWOx-7FD^+0HL;Asnr~Ke?Ie!he9R=PG1j}Etr$Us^4*S(bE5ZF@{=&~o>8Lwek;7CINiTY1uV;w{KP@o|pdl^'
        b'0i#1vddPErKuoN<=Z~eyq05bNK^qgYHNN%OpY5#cG_2B5WUReT}os+EjxdMIumfzX_6llDfB0{@qz-vNgY+eZIO@A7$)dCtZ'
        b'mq^`C04LX$i^-dSG`Zew(|QU@XtA_Oqas5az4OCXWGb62*;Tk7tYSoz#Yn!e&vE-1?MNo$N*!0)^2wh~YdJRYz^+&4M818cB'
        b'hzh5V?XmigIIsn`?I8@mwmWX9EDW(dHQelhR5sYr+B&3=;<L3Z|{JXhv5<R&Q!2CE~CD}iHdUQ$|wC8(6(U@ewmDr>^IBoax'
        b'Y}`J6?Z4fgX8(o=Yd{u5%uFVv591@*WcgWR$%^=NL(hk2|Nf<Z~d!v+C6MVu)?fZFGAK2(p)7%#9+@gwRsCS`o<De0E9Y6hG'
        b'u!eEBjyhX5`6j&DEmbx>C6J+&_@LGah*!LU?*&^<F+SFnZ(xnCD+N(6I&mcSl4^*02%St)NMrw7GG=@YG+$v|JV{9%e2cwF&'
        b'#SaF{Lw*1<4Ve@EE(0^~OBq4~xz5eMXrCQdjFt$N$#O-{zUtR?A`CBWpyfA7xlO-|s0$hWv@897evx&4%zll(&c^>iHB835F'
        b'7slTxEn=XF4|@&9mZ1D7!?^eLFc~XK=H(&~dNL^XohL%|`{VYFv!e;l-;W}X!^fNN>;g%N+R|kpT}nZv>E82AynwgUpxT}!0'
        b'>7H0=Sj7sV0&Nw!2<N&x8gLP407H2(Bks~l)6BDtfmNUv(1-#&4+r_Yp3g+AnCQq-m<v_8mzDST4sr4DR&myWFq9U-)`Yvr2'
        b'3sND^3eSB&ppZ#Q?f4G7o+8$u*FUOmwIWLm{_odJZl@s_7?!#YKR(bbGY+9x~}&{JN)%59Jts^4%8&KIfDl>y*>Lu$Imd_mG'
        b'CX7~gV@X^8Wg+pEi>P#24)TgxaYq|&@#z7{liQ#=<er@~D(9s&7H1hhD4W}SFNfU%<@5AQP!SY0LTc^U(H4(z^qU7U)tc-Fl'
        b';v>s~tWG^W{Cs2mYmfye6A?rxz+a0?hCB;CyUL7H8rAgwhBg**N@nM5AOrKQO=quAe{l=5td<67w8k-}QL5Bj{<(f|{5b9r9'
        b'voX5~+SLCaroKF$tLOXQeJyjwzOUH{*|KlRmJmYnwuKO~x7jK!gea9Q*%Go<$Wl~<5RxPnrIJb|DJn^le)si${64+Ef6Y8zu'
        b'RG_SnRDix=X37Ny$)LZ_b?LKPIKK@i{x6)M#@XU;UK3|*L+B*XVZSyNRAa%y=~9!i-G3`9lX=0rO;C0_VsMja4gbCy{QjDno'
        b'6+I%?UP?P~xEYMgf^O@8cEV11oWf>g}Ibp)vWOBX`u`QT66W2V9P#gB_pRJ(E#d+;7K+X2>v-{%&;&lvEkFtZyKoE13S+e1t'
        b'&e>nigJa|n2R%C)$W3px3=9=k3KP7N1x<i`Y{Burr!)3_Cchur-VAkGT2!$(f><Wb<@;{~UZbSjke#Ib)5RDo;4g*V5ZQILV'
        b'j3`OcZEM%){Ep(A=#z^8p7#rd^z41-0EDCPgbKz+MsBTMR^=%<g?XsPz7ZuG#$93mKLgBJoforNT7&cMnJtZ-+v*am^;{q--'
        b'RUh3|6c8#I(V5JmqD86Nc3)mlyfglYqRI<;0yr&!#1OS6pO;JN;9C4)|MY4CEnj$~q^bZ`I$y3B1k=zrv8%7lFGD?V0e4gp7'
        b'3?(E)@D}-fM3d;xd0nJxHcOqaU+lo1}FQ>bIbXFmYwJEEQX3o+9IE_JcGc7M!Pm+gwkeMMSuFk&Jix*SUD<K-$~%upTq|jS0'
        b'xE2zome6)QG0|EDJ2H9isAuQIXK|)xAMaL1V8mi&3#AwBGX1y=$=oRq3AknD`O~HYSbCx>2A}wNAhE7Yj_!ntN#dCg5<Qu4K'
        b'^~et0Cpm$-0M5VhKGY&y;j8JTP=)#_LwYlG0$mr~5gY%=*-!c%0@dR_QIEa??j6azkEG_885?0F63O7a%Fnqo-H78TUaU`Gk'
        b'gOcM3>;1w}1q$x^=%FyR`0uECUlc@5S<MohiUd3f!%7r+%FFoJ98I3nOoaMZW+VfZk1TG*-LDdUGdDv~Tuh`F+6|x^Y5hsS3'
        b'k%^;3@h1-$lok^Sq9C|2;%ve>Ny3YXciM@3$ZJrz>$NZ{H8{D)gcB%}0otqcS<#ZL|M+<)DAJwq7S*Dog88d5{)?bG>}M>)N'
        b'<fEut?wW&6-`FA1~t*q!o476{+lrR=6rTdAv=f$W#|><P=F`vgy50=1j^a9*PIn2KPfi!>?WGst+uj;3ksMEI3|**AT%$?yF'
        b'P`0eYG5aZko~{-cW~Is+kJcu2oFAI}ynHzFJtyYI4v-<CMf$kz5a3ki9n~g$|F#w+jMG;4(LzMj)*hLl#R?pyT}V*#0Y_5Wu'
        b'2iy5LLvZ>VAZro;Cw5!?{E-*AQR5oW02q4;?88A0HAw@t6js3=h23+t#q$bCuZc%4B&^0Ysz!v`Mp&b*hh;UQdmXc1RMVh&@'
        b'wZElJ66y%|{CbEt|T|5zT59kPIslBNwK~7xbnWz5&b5)LK^g)u6^$bT6_aUbtbN8WH(&M>=jJ*MZ6W{UO&f-Db)aH9ahUj3~'
        b'6@Ra26d-zR4J84DhM&LLV@`mP{PFZkO#)hE4w|iJEde(EjXu&nbWk4ZUOGtT>xGyoIX!)7yfAa(^lmofU1sW=D+mGK`mJxLu'
        b'tV@aFJ*PTN!)&y^EW5S%??lh^bg<717_m=+_iiJ7(Cm%Md2;LXXb8}&_n{MwdDri5kUziov!ozD1O|mZo(5<zRv#?Y#>l!v&'
        b'-=&Oah8s<8iShXG*1dUf-+^y%qN~zeW=%^yP`9L{4yjFu1+Wjzn(T-q_^sMRw6)4pqV^!~gVdiMR0j<f3=v3o=*sy)FANKt+'
        b'bVp68Ui(4pC<Ws;J}pjY=`!4UF0edmMaT41>@c**iA0gr6AA3ftoh57U4yE+Q!XsUL4X}bc*#@tTIW~M>YS&eG9Qhi9yp=SL'
        b'd^KLe`>r$lzysM%P8%VMslc|9_a}@B-r#c5_6A<A(JUDcoK)y#Cwx0<{0$V%SpWQ}k3(R)El@Qk{_QY>p5b*XV*R7irpqws$'
        b'ez#;LQd?2q$#e)A#dmL)Q-;N+gFC;|2@s9i`qn}lLF~u&>5M=sVmid3*{cOs*G*K7@6n+v^`f2mH#!>7EZ-7w6?8uD5l<>4='
        b'gO6tv^Gh5=v|C|d1r`%D2lsR`=uk6;XkV{8Y6GtGyE?&kwr~4B@s}&fJkXzGg2r#WZNEy5)K>PzR!sy+q~Iz1;Ab6^NfK#6@'
        b'^nCew<Z;)cfrlL)uv2Vv42uA5{V=SLo-8+d}V`n={>K2q+2>31cll@S37SJ6z8O=10n`_pPR)fgLW9muwIhZ}!s>Rn(tZC%v'
        b'!}W`DiOnRcQew$9re--MyDRKaXKfevZaSB!tJ6an$HteqWXva{ZP|4*1Q%>QK9Y`DvevbP<)<F_A}H1_;ju@^%^j|`4BrlG9'
        b'1&ZGGPfM2Urv*a+QAT7xKkvJOY+{m6N0M2&<H9v18^LaucWrq~N#U8z!@(U!KRyx%F>Lh|=yEP9l#&RMrt#@V?Tah7uin+xx'
        b'IQcHHq4pGGL+dReu0vG#`nGb%g$6QeZ?U-6<p_r55jj>*Np`66+|{?33So6ew7H8As=R+BZlf|Vc}v7RO63JDof{t-l_>}hZ'
        b'4I1U4Q37P-yX-3q*Em;{6V4`D87{`v@<2p=d+Q-gLD5=90uxiTKb9!7@COtdLW${+I2)O>ami8WhM3U=|jMhL08N95qOq`l&'
        b'f<K|8LOHym)80{R!|gR?&RBn+r{Kvg-8AqtCY~?Hyvs$wj<E))}=Q&!7LW8!1*aWjkC(0gv=PQCMKPd$pE+GX)$|o-$qUCm`'
        b'chPa9oD3(;hw9i-)8Qd_vdZ!>{<-Ny~={D8|Ovsto`6Y8b3t2wt|G+Ig@<yr&F4`z0h9=Zt&?o{4Kxg-HhJRvz?hroA4Qo_%'
        b'WK#o#Oujs3hc>m&~`m(=<<`4)sc>x40udO}co<$&o^50i?Yz9enH`R0PRN#?HeOqBj1%YRq?}u4ap@`mN4y7s(xw=BPWfc{U'
        b'`E6V1drhDl>)0sem!P$lgBw4kqigz>HxjF%MEj^2cMBDCA|7YmCq3Xv<m&qOV-)C6k<R|mSPk`c&jSvGP@yr^)9c`45mfU`&'
        b'4srBx%+<`e|HZOjMa^AuaifO69S%ob<kK9VU)a*0LSCwv5q81`^wCu*wT$05{dRbt!P|{a9t8WdWoe^f<=(Wr_j4b9B}2j39'
        b'FGI1^JG%y)8YAG}^8_*enRyb~$}JGudHG(f2{=HWo+=ixud%rop>&+tef;BdA^87T=ypQubsU&qw(PwZGP}=N<;hxblRdMub'
        b'F}xA=U^MdJH{itD5yz_aSfk2@5UuE~0%O$9kLN*gt@0!L+BNVpsw@wjyFTe<>Sl2Hw7NTQOe=Qbni41GEq@z-`LnqYsfx{C_'
        b'FUr(k+q_d(x-VGdAsc7)~HP28PP<H4}OIXW}+FcKZ{?Y-fl^+hp=Mt!YW4mXCD5{!~U3M0QwC}xJv`NY<nO#ZQwZsbD%amVx'
        b'eo>+IQ@(KeMn)hM@N1u-fPkJ0{r7PS>f#VA=;nqRogaDq>#1N>&fJ(;hap>JZJc;80gX-JvYnUdXd+a}xK#?07QMvddI_kxD'
        b'?9W$iUZ6A9)00`Pe-FhFE{R44|c`c2Y0QZk-4Dg{Us71)ed}A?qQ{Y!htX6dJutTPq^1+xd7$cld`S*UBNx_?D%>;0_r1G{D'
        b'q$qAXJ)CeQ^sF3V!{H83-g$!EnaYb=Qz{klzV;MU+~d{ZHKiSh%-4=A!`x&BqMJY~F$5bF?J}ZiCgX{ekBcRp4agS-zi<oUo'
        b'VYy!6?-EO4+@m-hvgh7N0v7!~Uv$7PqstuA0SlXhZCPz)6m>#na+fNaYT>g5~AK=RKuwj;i%+-@W82?W_(x#yfal+f%gD4*A'
        b'W?!Xl@54W)+tSTqdW`HWaU8uEZVdUA&55?^SaEOb{zI_dlW@LDG+Ythpu*yfDv_+o_J}obdqIWv($#Fc8aKmH=rvU|AEecb%'
        b'O>&?KU7@gb{xF)4e8_}{{OTfwNp@c|G<byV5e4RBs6|SfbRb8&%QrNcfRis4j!EhGp|rVEwogt#p6M3K;yPw{{-ir;yBP(cH'
        b'@Un?7U)Kt?p2$3l&1VS$F~NmG#?sXKT4v!jXtXuR)Wr{`hXTQE;LTmUt?bbJj3JC1{Ok)b}{_-J82fs%Qq{rIv@-s&vcgA`?'
        b'+D?X_oggXDMjl{JE-C9MI~&z)mydft}AZesQSMAUQ)&TDK37-Ij_4aZ$9>e^1sbX);odk9pS+ASZh&B<CR;+L<tvD@&k^-G2'
        b';Ab|9|epydl&p>m&l!_|Ehm>o~`zSK?!i<P{kS4p(P|9e{SDUAxf2Oi9ZTF`*2+C5Q`jezd#`!=;(5PHqxnR%81Rpm9ZA4Mt'
        b'9uVEKx@R)$YkekSDkQv4%>`c4u>1cdGBDC)b6!wlfRei&VD=NG6C=Xmqj9Kwv6)V|Yhxaa*XmBva>6@oA0j`B1We+$gkh*oA'
        b'Q<0g9<~v5>SNww>z0KmCxq=Eq{<xjG2haEJkY=|=Xy-F`F}@H~B~oua$O?t`v?oWtP(UL+y5zS$1qmc2mPp&7UWG3_!n~k7)'
        b';c%X3Lvx``_L<o4V-Br)604^)Odh3Wmh`Hp9yhySV4kY!(lZkDugS2+taA6jZ{Y$JWVW7KezIytc_5<?cT1zB6iRk<8-e}Ak'
        b'gl_5O&IOuvp-Wh*`@>c8VGOg@G_xYr5-#Hyax6`-k_b4D$GCATDNymaX-skLDwdy2zovaLCyo?~pq~M@)Um3jCWuAX_eR|2Z'
        b'1kJ<)lKuLW3km(d?Sp`(MVOP0SFK$T(c+V#Fv6jP`AbqOK7O6fv}1bC}23UrAPXy^6YStPo<wtJVbP#x+evi&bmQ6p~7YF`Z'
        b'|rCU$w@27ym<1()Y@nj0yR3Xb*OrXY7k4zSsQTrL*l!iT!<hGRY{tSVF6B}1uAvvPyaI+;1T^UMxH7^E2!teQ<NwWt|zFwF*'
        b'hamm`$Kzy`*t(mM1n52Nl(cOk;JN0*@Shh5<Rv?3vq&JrtnI%B3y?<i%PS3?z@nKOeq)jj^Im+nKHuko$}N_6c4AT}ht*c8R'
        b'8GkL5>;zLa@wM!pL0CbVe*?x$J{}3fCc)T8Xm%vQ2yEjY=V&C-t^$$0|XcA0~)>43CIf-$aVC1i00$47#f5AS9U`$@(IK>%y'
        b')XB5tiR*cWEsWAj|X}?Eos``l_=tAp;ceeqdU8b|t<s-<YVzN#bv-j?Nz?9Rw08-r7ok3L@rVZf{9`+IqC|{wqX4)e2p$G`k'
        b'kW$NJ<o|8X?Y_vDxEPBg7qnI>t6(4^JYjvt7p_(m(m4y9dG-|)u|4cUEu`rMv$2d$gEy(~}^CKq~Fp9&G-rwrfHXwbs%;vbi'
        b'6f$Z+QN_KsV>R;rQL@t7ZLG9X4mzh!8tzZ{5apdPPzAsk@mB_ko2w{b%={v85oDYT}Zn4XTNhCj)U9EY02Qqnc+Q-)kl_XlT'
        b')R&^Xq96C7SrDzop2}hhp&EQ$+yWF-vUrSNTpa@X;#lpsv%*43%NaXmc4U!NUCfNYYoR)0SdkeOO=oOyUx8FZYbL`(!Q{Y-t'
        b'?3sL+;0&7<rU3}zD7k4x_@Nguay#x6j->p;i}d=21(cG^4Cl><n7R4EpQ*+U7fD1kEEauBa6FrHb}g7RxVx~ZkWeR>oT)JrD'
        b'cd#`U?V*>MT8)#JNzxX_M(ZKqVEOfodU0IkwXIusLcRNAa2KfrB$eFxr^}CfYJPoY%3U_KRiO_V(zVirb2JMkvRJ5R}{t!Dl'
        b'vyhgWl;-ktm#YzbiblBiwEO|tSdr-GF)K~B7}G~^x|;;0UNVaf*k{4Oi~wjfZ{k4F!LwUO1vk0oElz}-IOz4{UXQ|rAqza@c'
        b'Ct;f*#%RoAagz_tmoi;_~E{9k{g1}=69njfNz{*o|O6&MZsJ8i(w-`qA6<q{~poy&e%EWPqC$`=QW2OU}pq{2C4;4mxy-(j9'
        b'MaUyOE6@a^4Iyj=*^$sCyG~7PJ^Je#0`eX0q8kv}dZ2A)<rZXh|LGSa4Bn2V&fCLi;Cso;FU^fW0Xw%F{oqCQjq24`1fbqg('
        b'|xnNHh3l4`n^1YAiHFQwLgdsMde$=yg8WvnrX~YRQ8M#0T%*SKbIlP(vR8?%MclI^^Qjel~G|~54Y6YW9&$D%QL0sR*<85^C'
        b'^<_puh9Q@_7<gv@!{bE4WiZeWZC~gF6j5@AxXAe;7o6Np_1oBT(SM9s2wDA$#@qs2$x@;ON{@=BdaA%Of4yGl3Yqm=w-hE>K'
        b'`?v%b%ZCp5@lOSz`<oj_AP+Er`&kiqE94ZH0Bw;TtRTYsruy}$}Woko|=4}O5~iIc0H0_k+Vo0}#w>5l|?wvK{^UfDXvHz9a'
        b'l2R?pwfDQVl4JRHsQ&G}Llb;Qc5!A^iBZ`LHBlcIm+>P?ZWu($n(Ol|j9+?2R7VkTAyg>y#>gpZL<!I=Jf1nj!1;J7ATdqbB'
        b'V7JPYP_80#>m*I&51@iUDbKuUR8w}~?xils=tN#s<n&!W_fW!X&JE=9k`qcK5$qf~_F{Mw9Vjc!J5C7ELHd}f)#C%~D1g?M7'
        b'kw8cXD8J6Qz5ze*pnkNWK=w`x@^mCFvwmvl>eHJl#fmpG!p+a73$}~>(3b=k*zgWQM^!_+4#<!hld<u6`5cy^twBDDnk)9I<'
        b'ItH;74*5RAE1Fq&jt$w~iI<Yq_&^^%WSs^ZQFP8Ojt-E_mlUlZ;kcd2WX#sL{+`*>oU~Je%fkil}HDe^)L%4onKk+`sfmRPZ'
        b'`(_ta`xwDk0Syt^{Wsl0tFtOk-iGfz)F;X{u20==di(fqVbSP**jFvv$H11`#V6$nKWh)GiFpCAh)^u=1D`yrHn`t=-m$Vlo'
        b'X|7q<OcDUi!G_mTMAXMIUd%$v;0z8)&_zwEhLD9#3Nxh937HoZXjo+pqkGrR5)`ugrfKzMU@WG?`a5lf~A;`gMo%XFhh}B9t'
        b'Le1ksv8m?w?=_-pW%J`5bSS+V)HYSC46^IdN1q^e$TmCJqfpL@KB(z`&DKMP7Qs6{(xCB8o&Ur*1<jt!eVfdQdiU+9yL}CYO'
        b'?jIQgs8|s>I?fI7i0_XVA7=0U`bZX{o5c$=K1HIdf9^sMdsev0s%TE8Pi!CsDGyuJ{WvZfteYiynK?VzuAy#ZdLOu2Q+>yrZ'
        b';^b@Z<!RocY3xrgNC$*n+_1oAM9o8;QtjL(`#Q0r2i0Qk_fEM&(t{*?p)`ydrc^T}%QLoZ7sb4g(yMzHK&PN`ZQlKt3LIDmw'
        b'OhXGD!Y)GR9)-yY(EE4`DAsj&o<6yCe{+?NU}^F#lHX9M`nmdxK(5kZfBWsJlwLb-a^1-AkM27l(US=;_~E@=52XDeAihtEd'
        b'3>(xo7ncO>^I(!`+F4{q;o<Y7B)M&3}z;Ub3MTgsTFqCI^+Z;vu>z|q5I~;&%>%;07d#EVDHiUyy3=VI7`QmdM4UDcUUW;|2'
        b'A}w)`bteSC=)~<@Arfe}ayq_q+5m>XBBu?j#ewC-0e4Mh0zH@3+-#BrJI}{&t03c0rN`&nheSwkykveuoC8@!od`0jLgFLVQ'
        b'as#HP%2^h(~F^e@P1tlI#_wgZ{Sd428}<@M!s0FqU27a%t2nbc;|eJRD>?L_QmMjX<z}q>GZuLD_P-2nD(#ICmbmJVe6GaC7'
        b'@}2m)1??11{;G)Zs}4Nmly<HQX?o2&}5LS_zJ4RqtoNC$Y++K(y@#2(3!|bG{3qcgn|AG_BC6r~G3b1yU0y{e@4$Xz^ebQ#w'
        b'18Ty>M@yUI_}(omoGX#~Ve+{Gu97;chKmK63FUEFhKDrFc=%1<_BKY^&)>IhHL2Bp6`GTGQk-XJ3tBk-7ltfJSLeisETk;N{'
        b'~0|ZbSZqBS&$>_D>Yvnm^;M$$vkeAH`^X!JqcStfFwf!ddC<{DsxZC6rX$<Z958wJFvBDVjM0a2{4ZLhP?021@qF@b!Gi?OY'
        b'd6;6@tB4X@_$_WuAS+){vv0F#-)<Q>0WZ+A+~hq<6-JYRk7xFqz|O@no?9gBHL&MZzv+Oo4)h)oR!2e=6vl@+IM@n0?yiP`w'
        b'CisC&v;;=ME;<KJAqo(ADYRT0X?VJZw)F5M5*2~P{xW3W}9mzw!uFCt?x30Fp6n@uF88KXfN1_^Cn~m67s7Vb4pNC^5{uED3'
        b'G=9b7I4Y7Tx&t@Oijc&T{bfG=b_j9x$Dx{2fY3<%j>=lZL?;Q|VvVlexR};l&v$N`4sBHM|xOesiEZi3HHiRdTuYNbx>@+k-'
        b'kdd{FqveG>w`o>mn@HQ@DZWaPCZ%l~W$q4nqLKSWT_(4(7s0!993L&Vq3Zg|KMQ6>u?&56Tc^IfUWmk8vr|E)dKMkFAqbu=^'
        b'ttgS~Le6yq@aayLokvj^!5PteC6`j0taJo<l4$Jte4>eH0FoWVhcANv5f2J=}k3enL+}iRIhFLo_p5+UnoUg~*KlmcmlwHzZ'
        b'wlM#}^Qd(jJ2E`Zwv*oxN<&wFbYde=LgY^e?P5ryt=3>g6y&b*-IYriO<Xyu+2;X98|;quZ&d>6OV1ik&SErsJE5hT87aSGy'
        b'Hcrzm>hPdJ4+!4&z-9*W03UnwVe$VB&m6*Y}E#6x4pZ<-~f$Yn{9452V?g}*P$aUsJEU!cZ~rmd87IyhzlkiItC_KNDDXC>_'
        b'4Q6%#`w${^3GTl8W@dhJoDk)ef?j2sln8wj9C)Qoa}J5qA^mc(jIKT|{Y3cD7N1{)Mjh`mb2gPGgU6d-g-XJ`*l5qN67Y#-W'
        b'0oXuj#>8-rCSd-U`kcP(^dzo)_tG4#$lYyOWSD3~oeJ=UP3h3_vms_8;i=Y;#YKL}2;ydA$iO+iHt2X*+KfrZAN`=50Yh^N!'
        b'G-RdTwcGzBA;4&-J-r`Ih(O`z69@f(t4=@_k%)H;clCfL!ZC})NUc8w2y<=L~UJ|FZ;z^FqJru?Ul6?yMVNA2|4@VFM#;aY8'
        b'FMV-<4onv)3*jTLOSZhE^;6(K5oD!v%^EXS5Lu@%IED%#VQ?#}Vc2UN-EU=4FL8#P+^?>ymRzS}+3Q!<q?hRsjGJ}-`ziJCq'
        b'^;ZDpX7vHVKOOUQuM!CKyH0J^QvY}_<Set;D(nNe?GekGwaMy;H2l9-tf?kpzU_`!`n@cxTXRvmKIB~;elea<7-B>=^!=H_S'
        b'Jdv5>N%HQD3jK!eO6wCQ6wF4ozL(S(NWY;0W=w;6pz*62PSSOu%4L3IZKpw)InmA=pbpao3i55MTG(>E1RP^ae`Eo40$DEfY'
        b'oJgOynRiU3=?9kT&p>|k>Di+a>Y83+u&7jtA@k#VJMQU5<uxS(%ML{EhP0hck)E827J|76%*HklMx%pxGx``4Gsjd`H;yGCf'
        b'>*Kf?#*3V?P{U`xkZMSUpDEXp_12g+Pr*P5eV^^O?#soMW%e#3~3^Pt!Gam_eWE`oqRlj&ao-Car<b^S;DdecwdVK}>+1*Ui'
        b'2OAi$9~axtLId}iq)mBj(rD^&_7xTR|Jr9yM8NGp9x!}y;?luPamYAxB}8Z?FKEeY<m9d<V9nH%_2?KK*TlS0Yy3b?;{a*3r'
        b'xkhj|5pQL$7ZEST;TmoSv2ewfwcm++?<jiS@6YXJ<jXTm+{t*r?*b6Au*8a>vb`2=9uxG(c4wW|2$*{<qLdyAI3fc5<kn)Zb'
        b'pNgV`%D2T_G0F-?jEU-vJtoug%<J=&J!$VjEOGci2L5wsUwfZwTn0eSe}b&K9~%*v<>4k{m`pdA*;Y0wjK!Y7EJufR}nii@Y'
        b'cu0!5=<=PlELXsWAHU8fIruM_0!1|4ATN_9`SJq7RaUElBzU7Wz-FAm18*lS5ZhK$NjN*o0{OS4<6UYVm{Ikh1TGd2Y}$PMw'
        b'`ec8|eu{x_vD<01y0mnJ3+-@9WaYA?O>^cIw--uWGLHmb--<@fdJ*@3U!8zx)%65ENjc~hI+4W+DR}?ttU`&@eK?3Id!!h49'
        b'EMcGUov6q;0q8_s1~>Pp;OBVXLh(;C0)H=XtWT&_p<t#-rtFo}4qymlPgr7R94w8j5Z=cE)5a;|f%R)4ZzSSR)I$sbu@%T_o'
        b'f4jHv3it0$k?ABNu>C-(xEkI_58U*bZ}g!v`aUDz$z8@&e|AqOTk<i^X2qzd3e;N)Ym*O1LdZ3KH2xGz~SHl@io^hpw&FEL3'
        b'lR}RK1til}|W=+UG-}9?D_x^ki`+^LZ+iFLiSNwlc;CJ8w=uW_(uo;JW2Qj)qk*>FUI<|3#QorBbo^9*MU${r?T*WSMBQ?jA'
        b'Vh_FQo5lZTFgqJ27{tbo539-`_A0Y&b@m0!RDS!_gKB$EsTEcy4WnOXC1dzH)V5L^3x_uGCS&>L10x%5pCr?+C6vdEtV)Vx{'
        b'OVDUu~Y3$Fu@KFw8cP&v=9gU&XKJn&DF<EfF^~dzLjxKy{my3E?_!X`^_+_&s&PujVzMT?~L12%}mIrQo2@=YFt!+AVRv1)D'
        b'bg#&8sllodt>94=HF(1Dwfynp<4`|Yn_ppV29ka#XL!gGL=VD`?VKu*6u3{Kl%2d&SdU6>?Qa;rdn2MXkpnZSE}Z!1kFEq`_'
        b'K%9n`?7!mXANIza1X@DX&$vb90#G>wW_MQSa4WsqSN5iEnr;Pe~$Mu4Qyr17QI*PB*U3R`=Mh-ApU+LOT%eDqnxRg+6;r&AH'
        b'4L8)Po!AYuxItdBJOrKRO%E3S*PD&Gw1s9ogVD->{QL$Pxr-jqXYF5P`Y2xn1X<+v6k-7x~*6D>y+-BQj7=SQKn)znKfK+yq'
        b'Z%6tfC8ka320lZc@TK#8(~Rm%Ayxbp4Pv)lvR*x<<1Z+@BFR5<pVfAdto8<w1C(>{Qf2$(2QaDDSchS3X$Jrzy=^@6<QP~4F'
        b'IItmULum0&=wjF_kmH62Ur5reht2XQr{U{Zzx@dInE$gA{_M48WDQD={8a#dJ9Tj5cZ_fv+(HJpiD6t+e#>!32%BBP(`ULDL'
        b'NM3~|Owv0VSAkK@2ZvR=3vpE@Z@<QS!GABXD@qdjx1##*XTIj2S?(Uc5(|6_D%$LR-hV}4(FPtS!wDJzMmOemdCCvKmuDfx@'
        b'`-GJWq{QMt4CE7R*3b9px)jjhtQu37VBC6N`M$4>W+F%3f_5?L-E4uTQoRhk#fr$Q(<g%5{tU1Ah_q93OKG4h^ux*U9Pe3Cx'
        b'eP+ZRVZOC|itF_?l{x$c%Jr%es28z!(BMGX0o*+WQN`u7?vJD!GNgsMtn~OM(VPmSHogIl|C#nhk4(vw->GdZj1NxM8q?r^J'
        b'P>3_IWL9+vyTiGyoDOpLj_AjqKiy?9A05loU^>K$)3h9Tj-TPocVPFv@s)?-RWlF|CP*QxeAaI1bxmg2Mkwl)(UPgS0$fO7O'
        b'n4Pks9w+aPkYgks%;awWVhwHo}O!Uj0efmiT4$hq8DY23!V-f#@E~+A!n@Ck%KgR`MWe!f}wL8I?-NlnqOmwjAKPVygK7kRu'
        b'>OMvc{u{-rH@a)nam@3QP3KKMFq0y_$hXjGIQaSjV%vK}flA3B#b?Tb5aHSj=Gh38em7VD><xqE1Cn-K_u25wNh_->XC#Qfy'
        b'ZZ+D^f~u>ZpDn_=!_Z0sQ7t%#sJ(rTt6AH>H}P|%xO((iUCnO>MLg=53cOxJ-}Pd4AMe#>N$sKNcro>pXaJ@)SH;&=U3gLW7'
        b'V|O+RH8*C}4}$L_Y9lgYlEi8(;iZ$C&ez+pR63G+e1Fc|O7-iw1VgS}$Mh+62RKQ5W{94x(~G;?T_r9Q7`tmD^X1z<o{IKGx'
        b'g161ZJtx}H}P5e)5|Pw}dgce$-QTVQpMB(LAfM?%-$!Oq9I))=3iiG)`ZbLE#c#bDe$<D60z0m<bZ5lhVl5Ybdp+S_vgo85b'
        b'K*)Cy*oONzXPMQrXpz)TujsTY+?DR>GGkQ(|i%Gnb)**vu3kxzixOxe!-pG-pbx~d(REK_xI(=7#C<(V$+xy5V6&vEU)9Dxi'
        b'3)%)Yj9Aeh;2RUQ*$fI5ehbrklmYY9?cE$nz?ZHuBzJ-xPkv@E`gQvr1(#m)S<Hz33E<c)>u8g~jI~Z>v`u&}6A*g8^=VVo8'
        b'j$SW^5LPb3!dyzI~BLJkN~aqD#muU2)YC6|ExFV05ku%#2>d<Ku^9i>8ATe%-BHxQL7yol@ch{r^DbB*GPsY9~^espe?m43D'
        b'QeM*35p4g||`hyO4kqj#!Y2{-j>c1+i;<GDg${@RhNAk1-YjD)j6U^v*tyAqOs^?W7A=uIUc>;inI-LJqS}-M`|QU}@R7>2w'
        b'0m((+wdUR{#F*>RhUk9m<yRPS2k)bU&j%pOvbYuok(c5i7G+`m%>>oA|%e$#I?4Y-|pD9+F2V7hii$l}3ynC~~dzU*NQEl)E'
        b'V>_Rx9{nfXGr|H|U=!I<I(%}qo=#S2xsbAm(pEKRNyai0)TD1JJg)A1V(;TC9xJD5{`1wQ?v%UV{*i<9A_X-ydZ);fdpkWmi'
        b'oF)Wc20o=?AJ6p>C%5boU{vNPns?%`uVU)9gSQa@NBm^0_x)tW-k$6In)v5eL3nr0+>H@&Sh~gjW|oB=GNgFVtXup~28i>`f'
        b'8Lsppq1H1Xk++E@IGnGo021s1AER6Y_MEIVTdXfTG}sx)v_{=OYt9I!F<Qx2^7CmC(tY{<6G$y(5Y20%~;fjNuI}FwubP+f*'
        b'yB!Xze9@?CQEtnKER`pX|AtLlPy3AY3OGf7;-sTN`iw`@QED*|xSqhxOQYbFJk0hPSMk@5Y&JszDJHNIGZk{7JhA2kH*3si%'
        b'e0aOmsV7Tq(U<UG7_I!gXm1;{RXMjq{C|G#f#*<+*13=GyVA0aYM{U3LEerH)@zl|y;fx`-}si*7=(lWNnikYz~Ke<9=ZshN'
        b'owt^?eb88%^xHeoYv|&+~f<Id-af|g&a5IGa|C=Gk-f-__T4o}^gSFl=<&rW42l^k?i&gzAWAMfof4;|D;GJeRbZ1VJyjd@+'
        b'i|<|nd-2qtSxpb1g0{fkYW_Ro3_XwC7vcYx|7>h;`$2$vg^o}gX#9J6&QB3<fu$3Jljlwd;XyE9vJo+$F#gdG{hh|gsPq<mz'
        b'M}tE3Y6G<nE9m2&PcZIi);&2kUVsKM@zUg7^zI{*LoyPCf}_>XI5?|z@#O>P3&^afAr+com(=RcMugaB9qQbQ7PE9Crwb~Q#'
        b'HY$IO|N|ECq`k;2%11D3FFx?bWy*zc>PTgl%4h#OGs=rk5*DZNL<))A!S-JHw5@Umre4dS=EHtmwyMcZ+ki@Lw_TRWPH>BMt'
        b'wji<ZQ@#I4e-Fn-@LBXjr_4ia<!{Nc$AV^`~j&4*2t{&ok)+zZpa@?434EB3tid}^e@?C9%nW9b;2rCarsi<wcu^4_wT4rtW'
        b'7Cc#_D2D`_+`@TP6!J}+eFSM_eBSwx+ii><D#vn=`j=kIfcBO7S<6d+uzX2;r1sW4LAY-wCyGn}%EHl%z%QhH;X`R6j)Ajs_'
        b'rEGuaU>bG|(vWt@p%Wk^SMa;%F*9(8Z_SyJ=0+JSPu)Hy11%;eUJjfa$JYiNZjYZ<=YWoAj(bk!ba*`5=kn|YJBW^?E$NSWV'
        b'G_jb=Fl%8fMdx-e?Kcbp4!3p%k-NF7emP^yMw3M;ieP2z?|`BsAPS#YmrwOR=X<MOnFKF?FCX0sxsdj2913}h4EGeaN8(y|A'
        b'imk{|R^%{PMvI-c>M~FA#8vbt`Nsc%Sw~iUVFXg{|xk-GJW<m^!kXC(yuk`#9HuY$`s?`y>5mh!FuIOPu{f4U#ZmsZ`f{gB8'
        b'-E5B<@-&JXqW(rZ&*Q{nrA-RCdeUk^t&&+mMc!VBg2M8O*p58Dm;aV40P;quO)^b@UZ6nsp>;JBFGRSKEdwI2to>;~D^7oVc'
        b'v`@;R_Z+6I!DFJOouzQCudFudmbIlXVD;bzz`Z43%x@09{m;4ieYsNk;i$BdFN^R))0T}{Hx!neg{nX*zNqN_}hkST8p=rel'
        b'pCkf1Y~k<8$}6NZnm*X{iirxftOBPzivYVG`B;)tXU`6O(UMn{g1B+)nOpT&77YGF2RNT2p}?tCkpUzsA8A)nU}u2dhk;g3o'
        b'Kz-tXRW(0U~#AGZ!%A<XU4%c%kGa{6R9w$<2QQfp*V>2B-HM59|l>o%Ay_a;tZza5;k&_28|VGMbE#_#YQ<6zH(1qP;m9K$&'
        b'r;goCKr>cdZf|+KPGj4|!MY)*$e7YDd!rcf)^yjIvv&B3|OT)NVW3M8n?hL`dywOIBDmkqFX!Z3aDSn)s7e&_LX2SI%#`DGW'
        b'AAS(xUiK*z=EwZC-j(bQyBLH-r^il3g=oFZZTreB6(A$A~m;PMiuKO10<`hhcM4sbZ}T8e<f3D}{@>@L)S!K9j_<K<8^cIls'
        b'adqyyUAoK2k2_>eF2J?MM^sB-~F!`3A*eihH^NYUN9Vy=!iTTktl}u)warl^4d4U=;s5(9k+q72(eoQ2*Hs9w0Tc!bz@T?4Y'
        b'_s`?Q_wJL_;)whO>8~dEov4d&`B7ggB)5dFs&b}4;hueBu}{TtiPkfnb$f+baDijaR>eDfBzp0`YIia)9?xIgpDI%~$_3Jkc'
        b'5@#xk729Pou;pNn;3d>Eat_S(4pMnW>VW_Td<I{Sooyj2E{gCOg^Qu<5s<J{*ZWCz)pGRRO4Ui6J-8LwJNxI(+mQFF2<<e<z'
        b'~omRCTbV!<-f7^}NT)00I)yXA-E8RubIKVtp7r?{#gJ?F2`@dgEP*f?&szwYOY|52uynIZUgONG`2JME>0YV;)9JTgR_w|HT'
        b'r9Y@QSrJbzy(In3%NE0ojo57>Xv0)h9hoBzx*!@wh2_1-Kw=y-Qlh`EK%I5=l=GI}+RRa=~{)9e<<Ivb9j?Jf?ZK*y%j%dgC'
        b'+*sfeLVM`!0fk*jPxxHK~K!JfPF54HSXpr@M%PQuFJPdt*6)n**mqv)kuN++hf1%}H+<vH@_P?IMeA&l$Rkt>RZ0z|PcT7c~'
        b'VBdw#i{5J)|6j19#*#gm^7M%dp!^FF%2U7zZCqtIHZ9D^+Shqq=BZ?b{cg^dM8?U!^%HE-2V)tP<k}zRX5b-a7V(1F5%24n^'
        b'33^1k_smzujtk<S>htU(;|8PQY>&-#8cs|lNJ<3I~~jw%7I}Pmb%YNx=>)Yck<ay4v4ds_FSg)W9gPu#9wof2G-`gbM2!3K+'
        b'+4Ty~pA<f|rMars}OoY`1^N*W>gO4U!a%s-MwBVLXYjO_6JaozhCXI2A>}dGC)E`(DdI-gsY?h#27M;5QPt*X?A%YKu0^cS3'
        b'^*5J>0=9j&0@<N<@d-Yx-rFmQ|5Gd8Y>y)F~j^873_7F?A5aF+WCl>r{!UQ3~FhUmw&i%l0y@rAp`;*Guq+ry6F6~{$W`5~3'
        b'oq3xsS3rkXN%tkM5LFZn_%~2Oo(D+n$pS7QYuBkc>GVw74?cDfOiybVQ9gc3$lmwY?D^zT_B*8oVb6L~}Nhm1|_oE)xM^*Rk'
        b'=X0C|>wD{1^{;Tj7*AXIEI&8Q-Cg?3yMYd_<WF<LwvgVM{EsKz0}(&E&hF3Z1@Z1RV_!KWKrOvEGM~(8t_>6v5*ttaZ{38U0'
        b'KFldl@F0EH<Jm3EM8r(`2+Qp&p+2RQ9*UqQE73OhKto@m-df{67V(o#;dy&0^@MUP^-IYRA|2>*?q~HU=aSulMMDEIU#Ye=!'
        b'hKwPw&tg*ynRW&?$yfx!oTd%9vS~g{~zaZ>l>~{Rv4>t#w}T{$#8O+&(wZ_?e{p$sccCir)fh-yiJ=C}xMS)Wq-VPAZJ@_s3'
        b'CFXdPIU+;Kt{3U10zA4;bnHTK`z%=SQKh03)b);!=WM%aoK%frRlcM`94S)lTs7(a7KFAkEgYQGaqaxQ`3!S03c#WXOK$$Ee'
        b'L{HA}`UfhZ=Q~pz7XmY~9wVofG@AIoE*HQm2TR@Qf4<C-vT(}ZlVQ#8};pAqcH2=1}5GcQL7;$sp^#83Vob#C(y2B5!N+@*T'
        b'#+tp*&poKnGfm*UkfnnK8*U(66|(iX{dzwNw*CCjZqphqDkKe<_ttVB!f8)W_k8{K0dUNgRw5+3i@=jt^LKu1Stf9f-MrBUb'
        b'r}liDMgPlUq1!?Rv8iUgH&|v*D*)z!pQXH%<CRgF!uS%{_&SR1+NmS`qc55@iwjU_oACFIKiBk=Gz!UdwkOKSka0fBpvIIch'
        b'K=j0ub2$$?t8-T^L?juu$hXj5mxJ+X^pv0!$j1rtTAq2d<1~g&%}+;fCg(2k{EN|E`@JvTNbNl9JPVN=~s6(E6R%Opa$I?DO'
        b'Fs)rsZ6;@$V`&vu@mf_`flePxm}5KT5~XJRo7u2u@!n79eZyj<1gaFqlDiMaP17g_F7?aE{YuGd}a`*^3J@N>PdcDXXl#b0g'
        b'a4(5a>wgGddYp8hPNaV~<yAo+eV%OT(e2xW`=dRBD5CN5iDa4BVY)ER&V~x^xP=)s2rvH?HuKZOs&Cxp`ovF=1Sk#NrEHvtl'
        b'1|3f-ML32SlCX@4k|b(0vl`DvcCv_QW~)KeYxc*E&lJE*;~l=^l!0cm_=A_Z09$Ul74HUkR{w2jv)(oYv-<4TE=Rg>>F0kYj'
        b'YG((K=#2{{hKUgopS!BVV())`}m(Zz2k?r)9Z+eZASP@i&cWk?hXnAX|xJe#Is=K;5Q{9p~)2Jv(Rp|E9HdISVNvYqHNF|?0'
        b'80eRv5?J3Ze5Q=n%Nw;A!CSa2^!}=~T1{3&H3Vv&+)WweW57fr3wf0=9a_yOgxKgNjwZdpp_er`tm1E++JLW*k~#yq=V883L'
        b'!*V;2vKAo%Lac3JioKjv{Wcx4bmr6Hads(*TxVDhVZmR*4Y^x3uOE|FlzBFE<KQN2?XJSV->$jtMBz}xnX2TAr=lUSzK;hBk'
        b'Q{@;GUSC>SI`Bk0_z~Uo(j059cMO!Y7N>g!i)AW1)WH|!5vlgxwmXcJ?<2U<WF)}~j$$au)SO(a{SUZP$jbZ4>w_}D~#&{t~'
        b'dgI6!JpyZ;su1aP%q6g@RJ?0mp%*6%NF<co4p~EHTeyLbejKC-e4pwsV1>L--#dl+0heBj`(}S@FX`8B_6L>BQ9+}k{OUIgV'
        b'JJ#8NtPPhjcd{_2EC1)BiYK=kwC{77RKU-DeL|-Y#6aSX6<?>NW<2Pt9ksbs|d!CeItu?_rUs`)m_oeJmBzA-1DHrDDdt3!>'
        b'NBD7;^~LD;&rjVTP)Qb-#RFY%x!Bpl^OU2^xKwMy1YcP+=+}X-54$3l?biPr+jj7}O{YbGDWQSeU369MVIKB@5Q9P6A%;mrg'
        b'2kF@@MO=XJE331HGV>T6;`;9;Hw%81!!3RZ84I{Wf;pDY%r4AwYsPJqO{+Nnvy@ARPRzOqU2aRLsVxNFZ<Q2}~sv@<a+g?O~'
        b'jV{>=>eF8K-r>CVT^W)ji`hh!F+LPK;TC5$>UQNNheSdb1l#=+Twz=ko?n%JV;up3jH)jlndiU!y_scNKo`EJy&|A6led5bv'
        b'oVunw;a#Kw4PJkF{vzewV?3uQCH(!TIe{1UhMt>QnN9)s49+z#+oZ9(`}?r$A9o0-`4utn#Y6-gKl4-AYFTi<2%K`u`%e7D6'
        b'O2mfy)Vr>Ve<F(y}~6M;6u+Q>*u2C|E^kGT2^8OqhUFN!JKr)8v~wBTx9^Z>I|M~0Rji_$i3xpM_mwno><#!C`sU}S_aQuXp'
        b'GnAWnVlmR~>+{=X<LpB9*|0I@2ECdqobaw{}eFjI1IBbSzW8#M9S;!ZR-UGkJ7u_h;nf5xGMY7?rT2o}&=J_gGQfi1G+V^{U'
        b's5{9$M4W3HjOz>mj*9!A}w`p_8)tv%%;4^bJpo;G3U|LcnL&x)gu%6M^>UC)$@#WPY?O?zkhM*}>*cmF=6e^?37lcoMCK1Ra'
        b'lrD?m_B(r~?m{u~DXjp`3^BsGs3?}b9ow=R@qBSj7f>$8M6=jd&IV4c4Qq$d%1Hd!$tE{dDu;T{aE!01csF+DvXCu^2kTS>h'
        b'+XjZ%pgiP-2G>0c#@hydek|95gP*rQ6df)BWEVAkQcDOP-FDL1uvP-sJRV<+Y}29tRf6%N0!M|`7y=xHH|ct=&n89m_N@BQ2'
        b'm9dAqL!l2f6q(FtpB}g(1r1uY6<H}4OhlL?N`f=5P#PbKz+mJ7sQwtEJx7SyKZv>)$0P=^gPjj4@_yXDY5yEWDHEs@kpeu24'
        b'9Ie-iR(vC|VnJ_)w7)NI%>&xZ%$q5RV#pt7#A59slE!!^!_6!23#EpaD5&v)3-JFjJ-BQD`fX;D1N?Z%sq?TfWUf-RD$z<UH'
        b'fNG4l{gGdH?wGxDE^Jj1Y>D6u`jMs#UA%(H@-==je;R`@FcS*eQggv&s`{0E6YhEli-r=&cxsw6<p<yyXv*=CZ&+upG|xs8e'
        b'^j6?k1%hNevDO~SZr7a7Z{rymemj!a}Ka>x@L&aXn&#T_K#nGVZ`s%DLKUl!r`;Hq63D&>zw-j0Q0b@C!AWk3#GZ00F-q&IZ'
        b'uvmt14QFXUQsgyTsV}U!a&?6V%{i06T*5D^OB!4V)YW}JS!oScyzz_e`Cc;$jD3#xUAN*Mmeja)kwdDI3bVcemDQV9gUq#!o'
        b'$|@XQ21sdMZ4DsH->|H`C)SkXx)w!(F;)k@iRLL@|RzNf>71Y7{^_pX6<#=Ck+03T#{D5=E#FbhHy;9b>~WTdC0kN&Q7P-AH'
        b'G-K?_J3yfN!~nRc|r7Z9``KyCRQyDA=NI!9AK=fdbFBb9AS=P$9c~%bLQbOW<&17`j#y;4vH;t($;wSJK)_$M2C8vSs8|zL)'
        b'uU^6=iBx|COR+?)C7TSJ*Sfr^&*ORDHHo-TL^mGD97+wEG-hz0dE&Nf)Z0*B{Eo!xtd!Iif8&8(*>Q0ZywQ`$R_>|=%MJNIF'
        b'1h2MGe%Qj@|(~EKytf<9YPQuRvvgCW}OX^m_Nwe`$`z3Z5@M(I|=^O|b)B4Zd63m17?6T&I>N5DXall#IT|#tVl7BmrXu1Kc'
        b'SDCP-ORYq9W|DITyTRnJ$-2Zp64+bPhpBZ%BH(Ve1vRDh3RL_=OS`|=F^@pmTE6Ss^PxAvOwW?X2fT`lvrDBS;I*ptcV03JD'
        b'fF(mIWEM)jAvVV_Zxnz2gd5bNPmbi73O-*g%>X_gRP3C!d4m`d4!GTY}pJikH$5)l1Zq)Xu&6$q6{_Xg^x}NS%c1=J+WIVOc'
        b';-RY5Ie2Y1o4$)bMZ<iN9nG=B7MNF5xs4QIoH>h=#pfI;HLkClOE>bh{-|{5LFnq$;#*WP`MU#21<aMj)|;<#P29Cp0>~FZr'
        b'<62`D+#Pm<Gs=Xu{ni%-cDkn!$gYMOBdcGCVe{GA>}fvB10d%qJYFgeBE^Rmzfgi>5xo=Wq9j_{51_L)2&v}1WJRm%oSJ-2X'
        b'dI=mfzuDw^Z&*l_xe7Mq`!M+)4u1cH^kmn_JR9tjB^_vsCJ9h0!^b^LtRgU*}1yQ)bqBiAvgjp7}D||H$lF5g_-MK}U_8-96'
        b'>QbeGpd^g>{He0nq(YZ!h%Nfg46N0e!A}yS!LN5V`&<PZyxT6FGkv`g)G~iOP<;jPJY!^Nv&IV;3$)^~@^E8pK631A492P2w'
        b'9&Y<ED9{8Z)p^2#vs1Zs{VF>Jd_0WIDO@lVQjfOe#uxBtS`1D{N6zZ%+g!=Jn39GBWkxnmvI6G>VHmau&}Ix(Kja(uXXlg56'
        b'Sk*$J<vB&^Y<qIo$}rX|?}Q+@ZVRoaa@Yy@MGG^n~mSI!f||f^&N`r%EjdSlW8mUrp^d*4x{b7{FXl1-`6>qKYYI+^x_1ouy'
        b'2fAP4ICE?f2qlBA4leymx~2icoX<VckX!bR7>EfZ(yf2|FF23X(NY+!~|*MtwL>ukXA;kI`ttPTE?V8tr^pjn?A^zWT$8-3;'
        b'k@$2vIN=l`Id41YOw>{Zd$IQicQ>``u;X)>lwGNZqCHZ&kMRy9GKh^8JGW;eD=ai(^Jo5ws(o$=756_C@s@&_<LEjY!IA#VN'
        b'J!yh)*e@t7HD4SM&z@E1F6omur+M&XxlsPo;$+E%w3Q9EIM(RhN3W~mG*H-^o$H_We_W!E*~Vw9ktI0PoRK?i84ancBzZHJ;'
        b'vgbWWp&aiW8CtR<;KI|R0;&={amFu!VR<Cyp+$8M&PJCR9x|!3Kna_Ma`m~;2W<+L~QI&m%`x1#2I^kaa^!QnqnMJTF5F+``'
        b'rF+J$&p!m*hWkTM0P1>~HBGA&BQaJ8zyc9U%ury4XcYiUvc?_n+joh=bz8_Srw7kAO!4n^qFsq_!6i9Z_0f7$}~NJ-Uzf*Rl'
        b'TB4_v=@BX4eb6*Er%-z5oaHCCFhF#Dft{S^WkmCHj97u7+<bVTv36!D)?-2+ecyF2mWNlX6$)`dGXY`#%kweU1E6;D#0t~+('
        b'rmw>r#f?CR>`yfDL@O*zZ9mMmW)TXK;aOHdx<#LW>L(XiOwI!sThbPCFZ3otY*DFVR)`FFI_nMyYvq^jeEZ>cJHv6F&j}G>v'
        b'Tbt2HB*mfeHf&QXffX}_4G-_xO9KZ=n+LUs28Ap|;sJN%ah9otgTQkVYYHrU^*8q%p)m~ngtc83F-#sL=Kg@pcA1{0UT4DzX'
        b'itdsqQ#5jF<p(P(f3jbm{)8nS2tb*&aRtBO{5vy|3#Tz89#u1Y^E)yZhU`5Ktdmra--o%JlJsT@`%Z20tz5IX`=}bEU`V)ZQ'
        b'f*!`_HfNTCq<^43@S_@1rlS`cI9Ek40&1o*(G&L?nT(-a^6{17T`>z)3uCCw012o(yh9*=vGVJP;?FbbVZ9x0?d0+n7R3@~g'
        b'qZZL^`Ud-Q*5RMsSQS{Dh!HR^*e0>|jUlXx`lTb?k&+#P=oZH8kG3%9pD5X6BKc}w!`J~Xg%nY%Tjd>1!fe6_36UzEUn>Bn@'
        b'D=T16sgl4YmdN2qRq2((Y2h4G$b3)V8IubIN3{~A;o34P9{U0|v^pkiyzq3=LUQP|NtUea;?qh+<@IsEbBirG*#aydor#<BT'
        b'rtR<f$Z#&o?qzXl8t(Hqjq;*|k<g)Q6WfJ^TmnAjPo9c9MZ#Xo35z3Jc}ep6d&=s*4a5DKA@Bm2c(l&f7!&a8iOqJ6E(y4pc'
        b'ZWS<-Aa7&@XtKQ#0?ZkS5dsa^z}4cq;1!_sk;H!Yj24dvz8+MN>F1OQhs)JH;8;6>r4pZ2Q;UzWXGa_Z>;H{9XU*pjA^joh='
        b't!#h?Um(?)6~>+*iCQYw(&5gAs;Smf=(gy!R;4QI?K5ZkT*<5(3J9#*m&Cb)U84`D;*6!!gE3wx(jrGm#?a;B*3W1f1OItHM'
        b'Ho?v-s!l$YeqzK-8X9Xk#zIwC9d{gOc~=iwQNlLQ`+6j<`_{5P2Xe}l>$)}vF(2+UKL$n=Wo1`iA-AN~>F7XS`|8)Xix`vF+'
        b'TA!35208Dijeeu&vP_vw1@i|%<4*#<u`v1}O=J8a1-TS!voa3y0%=0{DCJ7-kNeHRTQ$ms?goGp_B$<*a2_Z$3B%+c`nUj!^'
        b'q!N;lWa@kLJa4DZ@BRG#+g|6sFKh3;_S)CA*E;*W5jF!)qi24>$0bn)+xT09cR$J26?0y?lOcq>#uC&FNMu!9V)V_?i<=E8#'
        b'4{VXGd1ENd-&w9mfdWqLTK6~j5t9KuU^^_UuOm&TaGpN+!a=EFVv|_EfGYYit?VDr_wOOMXv?j<ijc`syv(|XL5S&*OgKT-t'
        b'uK+jWNs58Lz7jc}kq4monAiNmue|uR-$K4?N*v^@|Ox#NHf#H^B*^4ZTtF9Q3I4(`a78g>!hQalg){Mz#)ZkHOJ-q=Jp{ww;'
        b'CLG^pszxk%fWG8jBLF21)~nhxlc^!2b@UNkP|emHX=4MR0QzjV!)ULr&Mlv;{&3WmhFyT=|JB)~8|M;@;a9(jcf^l*C<0BX~'
        b'=b^PE26c*-b{d;dBfPT~$>LqbC6g8At61}GugKk+pwZ~!tX!6R_kq7*-I5_xem6NCP7+kp?K()J)9OXV&NKu_E!$GHB<Bc=%'
        b'c;rzs+!x7zp9WaIdMH1}^HAL4_AaHGJ|kan7*vnm(YXycBohqPUrMii)n5Pjgf1BFyWvY{v_P`j+kRcHsl>otxK>QD<^d&A#'
        b'A~^y>=Dc$LX=M1^080q&{upZ^~W1>fVf6qaNKMI(mA)od%@e4{OW+cg+k0EsGP;6?5i}S7-6{kDL&l!0W`BcNO>pt6heDuW`'
        b'fqn=)XoZ{o2gq%47?^N)_F=j1V{l4GAzUs{o2>V$wRuh^&k^CK&{{l0f)kiMwJ(F6yh_Samb!CiPkg{GTN_ms%<wS1SUy^z8'
        b'O}m#Tp-%j3QdmMO#~5ZjXEA47KjwnLqTbTlyHpr_ip#Ea%rRV7PF)Fj9$nizK_htAgYySsiqxeWd<3g0NsF~NA1XU{iT9GFh'
        b'VC)`}h1-_yYg}}lcAizT+@wGDngB#UWF7sh%ZPV8%=iUGTCHZ{*_i0cRf8>#rVDcuFQ(CGZt-Ke5`|i&3e%U-AU5U>cO&13a'
        b'TR;8eQXDZP#o8}e7d2e4_?jp^i=mOX#a=bHIdSmm{T8>F+c?M?irPe*wt+H^1KeSowAv)Vt4QHgNAOw5#g|U;9VDRC>8;1Md'
        b'y8Sv^rE)j?n^N2ah=t$xgz?{&VfwWZ7#@FGhq<3!)`j}J_qQ?a*IE<5CYS$OUuifSs;eywDiCaMU*4`jeRbR5rf+i2|@+^Qj'
        b'n?=I4#q&5qvUtx_?=8hDdrfAB*SmD8D3+x+9C50f=KQOLeER*XJ@z`VD7}4h<zz)d;5gyen`+nWe2cy01>+U`C=KO1Wkm3~z'
        b'6baDT@N-3n~ZKP%~>sO9&~*iOy$kPXCW-m%vrj1YD8@y<}?tLyRBhFz77MQsr=eE3GQEjR*?T5*?VK3jgHM;;6hRvur|qXBu'
        b'ie>m9<55d+^M!JfOaR2^|%JN;wD0o)}&B9Uv0Y*ClvrD7!Fq7kTdd5S5*txU7A?rH|Y!fcr|LY?8^UB&CW@;E%@T*nd>}7%Z'
        b'`XRBM1{&)&JX)nk`d_!gS=Y{cySj0}B9L?aB*%61slc=TQGp>I=<2LbER%N`(~upHCc>5>?CmT2MI|i=Y~$Y)aZ?JYnBF!0Y'
        b'_bQ*>xGY9)5+oOppEmDtL)^zRV)=+Nzk*MMPzzd0J;~Wxke_aQIW2!u4~;%8YJ*Uy?<Z$9TM0DR`e`Zt%dE#g4kv*TF@aG7f'
        b'TuO6NBNAbKwlCN$wwCDY78IB3Iqmk4YyW7(C_5%q&FHJF6!(9Dh)wPhqQqnHq-($ko9!S)(qMfVwj?><=`&!O(ch$<M>Pdoi'
        b'H;sJ+*}nFI9pcJd{Yr5f3#YWBW=jDxU*4Kgu(fK~;{MGC4da1=XgWOrl}Q+`6k{rI0cpO?uVzE3>mWFQWWia74h+`Jp3fEdx'
        b'-A3fQRhvmH$?FSX9!F5=r=LmVtC~CIeI&vi+5${FH(fRX`DQORNo!z@Nx2jdxXQW0A?GvAm3ivYs?zrg7>I;ada85M3z6e@l'
        b')ed%Y(GZKY4Br&#!l-lP*L`2OC^WQ?J*}X39}Xm!cBXBqBcLeNw&?xmy$LA$qy9iElM)U}WX|2y3c*8r#W~5ha_o@)8o4Pwl'
        b'3IsAXIQ@>34AjXG=KhGv9WF|sws509vLO?4%v6qk56!wL(E3Sd%o&y$W%aeWSZ~_529SMxBzc92t7w%9O@{B0{IPAKITebsB'
        b'2@d|C8o14B{+NuX@lHFl9>pnZ&xr@o@X&szqs_aCYX1xr-r*DR_dt-B*?y2QvO9oAPw|V3?Es%=1-M%3!{EaCt)E9tq68b8*'
        b'Kl(+~}}MN@kefKTj&=_^}lQ0(P<BR@`k!oi)Ga;Xk7tFYnWZ!L~f1jHk<GGV>4gn_p1B#%J|8%RHCbxvoB1)&pWo-wvK)F-u'
        b'L!Q6q&75p#I6@EENcI(?*kIj@%Gr(rgN}=VhK%~+@sL1kI!H}#lZp--(+!!23>2W_|<w37rvO3yP0-SPv!!H(@f~+f*khH7_'
        b'YS_E0Z8ZH2S&v*FcTTt(MCpgGO8Mw5AzC!I;G4n7;zdN&{#hpe4{6B!*6L@5QWG06bnj1Hx+nl~zqOh_-4}rLUuq(yrwzyu9'
        b'!0Fyu^7;#jRxlQD8T%PfQDl=EySd$ANCa0L?fTBrX=ceVc?62bXj*ug3NfZ!_;j-q(DQPA~DfM4dq9*chQ_;hj=3eT#mCls*'
        b'wAg(t8kx0ZyMQU<*?Rir@1)JY-32&53XRjz7msKu(i`2mFqZbzh&X!og#|L_v6`&hW^g4M?17<{0jfk0A6}?mKK)a~`^wPc1'
        b'yOi-X%5J~ESSPU{eGcWeKzhz(}I(iK(uqSX<`o=lv-kyDOV`O`mlPjuiwOM5zKsFn%h9u_KJkH({>S2T1t&(o1RqOll-TipZ'
        b'YO-;GkANQmCPA(3`0?Byj;)oH7VUdFAry1K+{b-O-Puc1Hj$K3uU17#6e<Y%0ZGnx4hWaqnw7@)lrnm}^92Tuhoe7y31Rqb>'
        b'lM_e>DncSI){m7z=!nk=B`ZV7Z`@>k=G*}kHeKXsFI2i#uXL#<<^=-?&y;oX|6~O|g6Q?Vce2r|BSnuM#4BPjTtDKm=paulo'
        b'POrJ>pN)KHzgcyw1hp%UeABB{n^@%(JGr$!<KyET@MAKiHiNDKXqr2zM>UQOu&yCgpEUNopw1wywrSLx;{N9o^4MH6}$#aPr'
        b'dOQ9^+9w{;8Wv7kPTZRdvgbUlN2TnK9I+zlA{Zj>>h#RV6gX!&TvyXNrfReVbmhY2Z-Ni9L&bdkZlTV7(J8w7rz*HE>EkT9P'
        b'sseLt)l93C1VtAZa1$69(ZG+IJi7Bip62<``x<c|0-A-31|=g<sUBgx97>wV6ph8&kqBfZ~PQ1dPu#C<dhhw9!LGow3)34pV'
        b'hOL&MeftSj!CGCfCQ2qA6_XJ%pblQ+zbxKVGqb&3o??DJsAyDkVoeZ>&y+MPtSidmTzUZU{R}Qf{rgBjzY7GC)Hb_m3_jEZs'
        b'TLL~-K@X$9|3dw#&*G@QnBgc0wY9J0Hirq3chvtxX37$CisEXQWio+757?i-MFD6*@1(MFm<bNtT?E|wVp)(-GM>5pHrY9xj'
        b'*PUP)R4l!$XWbq@d5`iWec{EUlMBWI9K{g0^I1%P3_uE4T{D|SERMCBHV3aRr`J^NvIOZkRGCCf=fh!p|74SK)>swK5w2SFc'
        b'30QlV{a{)2Yp?#gPq?NtG_W3~Eq5{nbU(bSK)=BIl9+D;Ps|i}l%pPx3HyPe;Q3lD-)=+=&f)e{dQ@!`5h*^P4~d6i4ol*n0'
        b'{?>Gmm?lV!x2!KLI;qd&U@G|?(<QrmwXsou7nVcI3|*ExiONLGsHtpucTTz0EdNHBt$r#r@(1Ph@nqyK^RurL@k9w6Y!F}o`'
        b'&8fWr72t*H>nSEOL0XoHf$|h|z;4{Qc&vj3O5^Jn|B@PwfiO8pVe&b2@LuAM5QXf-%br%LW4`s6b;lcl%k0AjuO*4a^Aagx}'
        b'cqsoHvXP-T*kl)iBTlQ1p767Vsh*X9C+BgHUna9@;AkY&WKJ#y9w3vCSN=4g`xKC{Me<XkFeCN)E=XKWbFpAP3ObL1Xrn@&g'
        b'X_Lk>(@o>K=6+>D80P)oX1#Tra1;a_G!*i7aJh-dT;U(H!`(MKU37`1nAKmYh%#~5}CVe&F!QeXN4}A+Y2t&fQa^shtBvASw'
        b'42!eVu{2Gj7gq_0^Em;$EY%H3mYuJqC&+XdsF>_1Sj<{h!l~FN@mbF}RbYU2yqQ8fu+5Zt^ms9zm*%q~50kI1mzJ?h2suf&5'
        b'F0->l-Y5M6`+%1T}o15_-Ya%B`TgM3;4Hnr0vC@g*`pTcMgrkjM{P@i8r0OR8lPqd^4j^|vslkYj8d8k0s@*4Fz$!(CXkI&N'
        b'}yGOv%mgkb(t~ii8@rB`NnKy7H@3^{rgL@rf%^S+vURz@j|4Q>rb`TL&>@7-s!5~21VZP1cb(d0rN9tRTC?g3}l!{F>FR+1^'
        b'+PfS3dMwriM^M_GRy6NEA6s~=i2zLBJwMXz2ts^&!!A^dZ)OFn9_fc??g$eV&h9^z(hm9zcc#9S;J~fBpiM4X4w|eBUrX^_B'
        b'6Eb1OCoC0@Hn<ur3Pf-6#lA^)2tBWx0FuadUFL-e(=MX*goRG;S)Mp9k9HQeK)Ct%!OUJijtJ%A)6I#D!EVtQ?<i8>|A$1>T'
        b'JVmtI}a0)JWR5#krumZ!KGenCz&LINeL-g7^1uAaI)?;K*DFx{uE?G8fpR_%^%?wfJ_jXn6O?OVdjMhFFt+(uExb*)&_%IG-'
        b'TY6}H8k-}ev>M1^)-$<nC<fy&@ftRMjT+ZC;6T#JA$Dfo=?);1`qVX=tNRYHM%C9DCB?Rcc3Y0{L!%!7l57~O|IqUpdy7n_}'
        b'*h(Re3UMAl->j<$UhrZLhnnBFX`&(GIV&E#KoyWiX2rA5^V-b=ZqJ~ms!44X^t-zy~(x__32P^?W8&~#`!+MFx2ij9W@rIm9'
        b'-3D9ULP#|<Ik#sV4_?M+j{R_DfUrZ0mD7a)!S5?~E~gwN$H2Pc%x{ha@KmTBxb0#Hamsr4&QxB5uJ+S!Pkr2i4)K0{y7!kl4'
        b'&{{^mJT13B{zh8m1|cHlDiSBI{I|A8V+a{K9|YZ4XM%Fp7zGlt~-NGd1!0Mb~2R_FG=i{QrratZ|OVs(`G?%R^TrC98<`toq'
        b'O)>p$B0m{??lBF=*FdMGd!!{{Rr<uXkt4=b`HBPcB~Dyd6NmoIk;SWUZGT*~gXee|Cxg9Agd79G40gw5CPbZxnMImWxR17#j'
        b'N0W*Zj3+T*SJt2TegUama&Rel5X2YsR5iF1d5AAtv(FajX@g?gDHEnsLCN>G?#gn+Q?3y)sV!1V9Kk^*G?Iu&QJqWXA_KrHg'
        b'M7&k72<yB#2@A~%;bHeK69pX{ctU)iL{yUxthIob-vz2KOqGwsqQ0T-%&f~IoEBjkf5r1Wi2Gf2bd1=hG{$ezy=+~MKmN8r&'
        b'H9V>Rj8hjB0DXSijBn-H&?AsEWw}C+m=<*%ckk^WK-}eqvq!~T(2UKHn*HblJWNi?ZWPmGf)L5V+FLU8z;|?YcY2uy^nI)$4'
        b'6tBmCNk3_qVp#KCI#`WqBhyUmKjz3DtHs%ln>FI%-Tb-fv{D~Py3u9a8-;{3kzwZl;w>NZmgt|phQ|~Q^Y-XWVp9Atyk|3c@'
        b'px5Y9C~Bz?~_#yZu?%`eeYsz4=qyQs`jrHPh$o<pRh}&_9U%3y}tjBwhNKjS+bK+PR&hnhR9+;Fv3tIFMd5RzW-engMKB)0v'
        b'|ST|hscsXZ!blK81rWNYuA1Mj!r&MYCbp3Uz(N!*N()1mdlK%N$mQkj%aS|jwIcvfw+Is;AxuTJ`~5uxF0RPJ^=95`N6W81)'
        b'%hep5a^t0=h;MP4-=zxA`9p_m#V2aKbNn9ZzdO^IJz^fqy?E<Iesi_G-^UBJ2f=pqC9vQ#=Aw_@@H??QsmW?p}w#==IZA~%N'
        b'U89Li!GZqf*7vwfdJqy9?jAP8AV=Y}Y}wD<M6R3D`XY+JpnI4*bWsfG*`;D@u1~?}F^v->Hfk^%LBqmKCqSoL%HpFvHCWs~$'
        b')y@Vf|0N&b=PBj5ZUpCzF6%Ju|rdLFc}9{*Oq*}^F%@K+dEc`9a=Ey;~bfOiI?cxt)hS{MS*uJQ(HC=Fi<Jaoe(P)0kdlfCS'
        b'bA$<=l_GWD_S!0Fx@)0CrAR$Pb7aIA#$<v47E8mp1#+dx-1Ox*P0^qj*9No#LV2&t=d+8e!BUMh6E`orhH3RER>iU;j;cH5_'
        b'`fT7IO3Q;-_wYT2$llyQf!zVsxbE(S$!O5Vk*umIsA&B<{RACaT}^A=(_1k=<fSP=ZyCqd_j)5w>LJIMibQf+rlFbR_WGtWe'
        b'ZWzW50h9H`mLh5W0g>1hskynRZQ09JNUZtfh4Ccyt3=%>(QAJ$NmGH0^7@~99QkKr~8$;7^R4fL8Lw`9V!BVeKJ$DR#{;p23'
        b'&Bvi~3EuX5F`k;lp^E(0kTA+tH;~%2r`hTdVj9_6A^%DggILqxhoR~S;=iU?pV=S*E|Z+^X`E?Lj2~V0bL)7r2)};t;hk7IR'
        b'Q+x9gY=RR9Lk)?GI*D3jf3&idezaP+K6!TYQnqn2=dByxbTu|o&$6af0Y(ER{)8k$2+R{rI8_rakIIOForBFgWsz#l8HvAxp'
        b'ZIS0xjg{J8OTYmVz=W&G*keg`w!eyD!^bIuR4a6Y){1u%LbS)|F#`;*P|es~;}|lv&mCs)avbt><;;`5QkIfX(ahHexCs3~j'
        b'7u-VT`~Duep%*V`R%&?%zbkpD~$<purPq|DZi!KUKJyX1LSkYvXtp?g;17}Q-=FUj{21(nH~{3R9)s%zqR2emVTWd8Oa!#|k'
        b'8XIq~yzd3?JzP5<b)8u9KJ(T0P@iyc!T?;BY*k7!jA-w2XW2PX~xLmh<ls^vLGpV+>jMg5gEj<a&7}Pp^U&TKF)SwxlBiMNi'
        b'LodoroCvjJco@wKt3S7I10+(n(o^53Lo!?5>??_hr*Ku2cVODlw=)cbenz_a#E)UH@vIQId@}?Fja&Y~9h%6syR6IQzBB;|a'
        b'kBLmE3mAk9&TQ}<eUPZnx8g0pO=K8kSTh8Iw1=4x45a>SCY*JQK?iM-_KkHSAn<2gR&u@p*@!yd5{%&UR6l%o)rN{gOj0l;^'
        b'aMU&}K_}wHO6J88bhtag7$mNYBNbwAzf3x9HBM&QVd2R1H$VGqZ#H=tvL4)#F6B1f>0FmNH-d(}snZIwxWfzQApCl$sj6>bK'
        b'L^N&7<TcY|lMkAi`Q_lIbFK`-j$2??Ln-bW^K)5du*`&uxFv}n?ej<^h^%zn8_k95J}*|=h{1T`=*n7r`nd5cC?E|c~!&|+Z'
        b'v)-^D*I}~Y?{CF?#rNtqqyZ451ecg1F36Uk)JD8r(0C}e7<_D*jQ0>kpAvu|3^04o<;l9!F0}pIt4m(eT*uZkn2kDKU?O@pH'
        b'$j*{;x1gs*Z=A+#`=1mho4phstmehqe|8*#w~WGH`!3@sUa_d}5thS%Ls9phcypZ5#vo5fqQPK98Tm`5#=gDdMvVkU>c1I%+'
        b'e3|-x%y}Ks8?d3)e=6p$1)72tzkuICkrawG$A3Yy-Jx<+~5k%kL<iQZS?Zk7XX`uFO!$MsbPM;H<pPx6mYZ0Xyw&eDOUIf5w'
        b')C%)Szs4WH8ZQ8PqQiUHerf4m#6JV!}*uD8BK-{9rB-hlE}RjC0A5X-2=t9sOI%Q3RxXl)&=I=sf||{gw+;5tGAEOvu2^*Ad'
        b'zT^!VKSDE==K7|MR>)ZK?1s8QaF&B^aKXAp>mpDeyz3I?z6G^}L-kGhS*GT&Exz@RT{=EEbsjbN7F@a*YfYH%niE^wNZfG*o'
        b'{kHw^9==xBed-@nRnEExBcWX&Pd_>2>(1%0NAGIrq&rO0HH~-|0;f(aT;NdJ@h?mkoJ+Qc)k`w=LavAPA-^{B!yb*;={i<l$'
        b'5{v<x+uZ?yI2Pzrvwia@;}lqZe-hC}BaH0yEjxJK=*i1dv6=9sff@o-?N4mH;E06wO~>44VK)Qc+r}Laq{1M->hPe%O+4gAi'
        b'c4I}Wd+4LW<@WZ8py{QykZ|Sg3DW~2&V1~G}gyD7(~yFk%{Jiv(`8~EB~jD9Dk*=|1&R?<hZ=1-F}6mWcoWGAJiXbw1H9&@D'
        b'B*`+;O*Tet{XlOFx}o--DJiyET3L^rP#ENHpaUm%8LTHcAbF{*B&Ie&Kz<^1bZCbFG7@P?qu7>7SRk0o?{YzUmizP_f19J)6'
        b'}W;(6ja9Ng26gPe_crtn=XC@v}uZoj&Nts4T}Nd(u<7G}tsN!TmSeQCYy<4nioo!%7@w6NFBz+RIac(%trIeqZ*5lU`eXZR&'
        b'O?Nd6CZBZJ_KSGOK>g%zWiCf5B`uc45txZa}^;y%;wG91au?;+JCRy}niEw+Y_VWsPYip1?OTBb(JGw7ddeLZ?4}!Qm?gI%s'
        b'_JFvv-%%wk{dIuskr=TA$6(0VqjJypqXWeT{lm<<gExfGjN$Qxn0w@L-Q!{yb|BrA4cQdwr%afTJE&6i{QAZh08C1oN|#ea*'
        b'Q*hTKE~ZYJ{W*MZPgy<6J}6i@zQQm^(3k`ENByR@*}ea`HgY6jBkKSzq1n6%Zo_;o89)T%6vR(`Z(;cO^S%2IQW^))vC)1b{'
        b'|;PJkMY#{g7jxnVJPz1RqiC5evNXFV_I3soq5Et89?-Z1J$-+bh6iv9kKpoQ>ib4AvgCqFi$rh)&C&5qm-hLTSI7>OCa>?Oi'
        b'}*(oyWqeSxSR=)C@zN{a_qhws~2uA~s#9e4BWzX9X7grA<c#YD`vTXh&eM6to66m6!`BU3W>a>E14XMw6seMh^e76f0&s657'
        b'upkXn<?nwp>x_O{w=Rl|ghT89c7eC}Ti9mTK7>?`|qByu`M4|Or8Ygl{9jSV~rH~t@Glra{Z^a;?U!s>*^B-fdn!lK&$&Qdp'
        b'i=AZR*ADXLeRAUYvj-SR3QcR?GUo*CSN!2EOzaSNjhnqv23wB>ZgRgRH029nDj-iy`~J0m$AaZToHMU8J23H131m8LqBzClg'
        b'X**f1_W50E2tJY%<_jRwvh~IKwpmZ;nlWOO6n?~Wq42{h7nXmrRNg|&7tPJ_6x&cw5BEh^ML*vMhDiLtQ3g6S^aSZdKO@c7t'
        b';wdse%Dn)12OnO)!K%6ExPyK-9Qtabor}Sn>L8{wT+VJ|x~XrmNkz5o#ZDzK^rrh&oSL2CD==B0<I3o!$bP7O>~V*!1IYHgF'
        b'4m`eA<;4MYta@UHS-MsJ<$P9NBG14GYsSEB^Fl`)D9l5?B16^2exy1^&8{eXuC5fwV_2(h-=KnI(duaC(d6I<^GD*CmgW3Mp'
        b'?l<E}YsqG)TnR#)@)V70rz$O}p`jisSGIFaE*0m^6cG=*}S##*jDD<H@B})GDkVj4damK|4w7TJ@cZO|3`!1l_{DRG%HwW~Y'
        b'ZJvJ0;esCLme-Rn_JWT86w5hgUTBzYorz1MN7D|ug0588Nbtx?b8hc>E6_Q}*XpK+LHdUbzrIWi5d!RMD<(W~>;E6JJ@vb;#'
        b'*#q1vHoB@6(giypBH?h(Fu3;cHErasRF|b@6+948IjPtJ@IGZ2qT1X+}T2)mLf`buSn3bL(Hw6)Vm9CFi={$>LaWVEYSlQty'
        b'H-6kwgl0p)crb&f}2eWlir`c|&TXA)A_9urZ#A7%hTclu#4rS?mOU5mBkz3AxH3ZSs;gimoXOqQ{}R9n$v*3tTktXt&pw@-s'
        b'(ZInlx{A^#ZVsBBDRYH5EPnWFeY{+Wj=UN}UTTs)bYKt<m1H5rF*UC=?@;m@k4_wn&VY<S(0WIi`k>zG2EJ0Hw_dDd%uQv`W'
        b'1UHvsPM&`gA5wQVB8t;Q=o7Xp;b|w(IlIGSJ#I@cP;@yH5m0_>feS)HbHq!LowmZfQb(@tO_wBon^amr<k4KDcL9<<*o|pCQ'
        b'5v44|RKLHe;tU<MPJi~lad<uDOF5jl&AlN6dsaX|V~?hr?VZbTa929~iD0fE6gsE8#@xs}C`F*$^(hMk5C7uvXd|p=jh!sgx'
        b'}^6DLaBImWMvM9v?MF@OP}5%{gdEFk=9?AS`UtqsrvEIB#&@jG?(&$cWFWw4~gbR%r26G;I^Aelu0NNWUt>FlHJ>gx_-IKq|'
        b'a56Rk<SLr`9A^G-AX~yexMW4{kqfZthpaq298~3O5J%sUc*AZdP096L6i|eWzlhB)WaBf)Ej9OagbKtw&F0V(V56bB6|$x1G'
        b'U3AfuG5#HNIQkLTK&`p+^H$3O9rwxT2I$4nZQt%6C((T|yzIl!Urb*z;6Ce&P`Kl|1zo()`O<+8kY+=3KT$Z7oj7wmw6*`)c'
        b'4XgFHx({Cj+vgAFSj=ihIfll<8O>hJgNGIa#j}us+tm-zE9B&E)OifF^{1F1Fb~m>8$E!ip8H-Gp4+SX1DDCu>xr5}DyHc6L'
        b'?4U#gZn0K8oAmXN&ec%0gHC=J^5IFcpH=L}L-P&Bn;imp2uZEE#_qL)h;=o!pSg>6ozoxpeMFXm^lvV4MM#OEzN6nCk8BO1l'
        b'(B)bKvPUrdIucusTpQq#ermbaUkayEoGJdQw%lrcu}D)%9;2iI6XeC6vi2f+*ZzJAYY4tQ~kre1PG>M`S^xw%fGye*u^`{65'
        b'I=XmK(V1E^$Kxmpv1o*JjkC81XeRvrrJS=?8KyzNCe^h`W~q8JNJAcGLXY4<>6BVaIio0cxpiJ9A~Vp<yy!;%hH0c<|cF-KH'
        b'miM^SMD>s?kb)uMOrdya#{BlT(e^T*Z=2%c2fnUN`sLzCBL7=0PVFz6EC52CrifSxc;R5`s&phiyN*NuAy8Sv|8(EnaveP$y'
        b'MIIlCJ&ekfg9S=6((bs;Jn0tK-cwksArA^{u2b<l;rgW0&fN#fOz;L271w&d~s3^wSLIUKP7YpAp{Q@~TO|jlj0L>L|JQ{X$'
        b'z$-eFq_?`{xE5oXz4I3b43`c4S~bW04=ch{qta)&E`!J5n}mzbcqD+wd<B(wG4x$&eBw!8D}l0o)Y^Ycr&|tysqJq|=-L0OF'
        b'snGLck$*G1dCi}UiWow1(kigcJqb=c*-#>pu(bu=3U=kw9wKdA;rW-tI4kz6KJVfT8Bz$tdFSa*V^o#r^3lyFQ4J|C5y70m#'
        b'j0iK|mH|=fh^q_HrQI_8b%H&EXh)c$2riDU<_pa+YyAI)s0D#kyO03g>J%AV`BsXMcC6e_SQA%3hg=Bt{Gb?mxOzsDlG>x`p'
        b'hgbuz>=`t9N`GeNQY@o<f8==%FqT1QIGj?hBkYD2#KI|GViUz0ksxJZ8-bUx}fZezhgd7;W?^((}GTOj-KeO{cu?RqUz`0+A'
        b'%6)gghcyG&CyFWP~{5Mw<_4Vq4ehVb`@~Y~e0=Szsqs{#p4^h|N3q7320i6SF{pk~IQ0sf`sl7H6w0oE{=N3+YybAS^ybr0+'
        b'<-&1%FCs!#-u?~I<)YADpQBpdh=U<V+D+CUm>?xjElqxm8`|UNUKN*XAvM*KM#7gPcw|@ciGaqvacCs?9mfs%Fg)de!7<I_<'
        b'XD|LMk%W}eX(}Sms}ADtV%Rp{S>z@`;pgNug~#Mv1D2E{+rLxG7eb{{u)eg<HObyVH6PY1B+D!t{7T+9ho9p6oFe$^RCy3tO'
        b'=a|<iw`MtK}abEk%mUeeY7<*^*#&T))Al7f;EW-8NvP7w!@V>G3iq_peMa_xxy9FPA(j$~jS}eO?~}nXK=o&-zp#XS0h$q>>'
        b'19YBXA%@G63_jQK6oMgXC~`|sNdYQo(P&MPFfE6^{M68+OQ03@e$s>Xj(gVxMTtxkIubaRpVLg52#vI{i}Mc1@Qfs4}5^H#I'
        b'Y=u_Ig6RS?@j8I|4@%WzbU!^WrN5zW0iJ73)w!Qr}8Dcdl`1V5i0s(pqOKkhO+(5iCHFYqY3u@~|lU!uDDC7B$TfnHLq_UXI'
        b'MxZ;Pm~q8R6x1qTOw-MnQ$}++X2bQtFNeTtF!aqiUMCp6=py$s7>82WX?D`_Zo@#t^V!$K4iU&EpwVdalsty?rOFi#XOk7yg'
        b'8w$vtPN&J>`|$^L~|4l6!&iT=Gw}KMkco2omA}s;Ci&P%I^aQqLT>H<LbZp*Wr_?%L#ASvj=ey$;Qq*5JT>?PyCO!I<y#gso'
        b'LA>TVdeaFS%KS%+UN+43h?lV&LLRYgR~<r{r44uM(f<ByK`nTvN1J;n^5+)uOg|LF~sMS@rZZJuBP49Rq%C*Gzwrs08EMK|#'
        b'I4xv1yOF;cdNBKCg-&VL+3l=tGx>kL+?beXQ!WcOCev>@egHV3&L3*lf&=G*C0Ji_aVP?Y}(mzkGfM<80%M^^PVA|_oQ6I*{'
        b'Wa}#P`=xRjC1jKN>Bz{STia?gQea7v%J3-BAxqbteAE44Q(Q^c0P&t_x!FukmH2ct2-GQkBH^eh2R!gm*bq!4iX3FSBe8<4z'
        b'iZH{uITDOY8wqqRoIyS(4QP)X4<}E|?8mbA@A?5Xi;Q|#5Fxay_k_9AS%gdYG#*-e4!`amh&Z~N?RTLhD`jHbMG}M=Tv~82c'
        b'T0wwP^Slu^&c36FBk#J|Dk%j!2~?6rHXv4B!Ht=5Gi{jE%>vgZSurNK~Wt4I|V-+Wx+ZHeR;)j-UWvWg<iH6f6*YX@_C0%3M'
        b'noalDjZ>WODy30R$fR7@sU>MlCaHZ$ypB)a>rj;y12kkpzepU6{!UWTrT3))Fi2?$6QCdUV5qpK9{37^7JKavqQFgg1(q&5{'
        b'>t;|7=4k{1t9y0V@_r|P<Gx*FjQhT1b#k9q`=WB92nX2%XOLiVxHANgGKXaQ%qdL&OAM+qEeN8hFkX3~SWXg1@7r3J-5#>zc'
        b'8nSbX9An7av<FEJC8BtWrfqRW}<ZZ@tztBslJ_dxx0oV54>Of1(?+gb-1*oBx&F8nRAP2;MO`Y?0-Ak$M@xQye%)O(N`hR$8'
        b'Q(xMLt($dW%rl~VVGj)w_3}F)TIh|z@Z~+$K6(rk2f>sJCX^4M{}Bf5O8ECRpOwNvO!VIUJvnTUdTevqSb{!9jrUR0ZXc=H1'
        b'*gMo(z{pws=qt5U+?(fPYZN0P{HWk7Q_bepSL^0yPy9f9!rrpmkt=@Qod=SP&@ymY>5-vg86%|>>+`x4E@L4us|@xBBxjwsG'
        b';-a<+ds#E9CHoe%wi30|PB)-VWMD7El!PiY=?cfN;Z(_|;+uC5k!j|2pfJ%s`B*`tJSN;NLc&xN|=a{N|v=foJYLgN_ukSXd'
        b'ppmv@K{N0g%){Yt<Ct}EzQ^3Y!a2(9GqiOL8hZxO^f<D0b9;A3~F`c*$Km<?gIe!H;$F(ob$-J2&>aUgqjN~wuP95JXpQ{Da'
        b'E0tXC!x6^ky%|q*4rg-lm918tq{9Uw%2SZ->qi0{f{{2@K<!83rN|!EPg2vD)`n$J?l+fX{6^E04CP*p#g0aE)>f@1npkMw-'
        b'nuw$*7=75Xv?rSc0V#Gv-|Y;b+zCtrA`}pZwZnx=-bw!}hP9gLPJi1>g9aq$Tc+&u03;c@$LkIf&?NONpMuy+9B5nfn`G+|p'
        b't@&^$p>>5P<Anw^W44yLNP*)2Wo<m%1MpL+{kG>+&y^HSlm?@mQ#|?U*hN?>w(XHs#crUGeGF`6&=~87ZnGQ{^aFi)`xa@N)'
        b'`!;>F%oeMSuW16Z&+*H)uC*`*kG|hhm<dY~S|&JqF4PPmyB|2Si<LnN{?rfieB%2!akP1!44LTItBDCQ;JZk2TeusAI0>_FI'
        b'=i9(^^H)5CU>-M7_D&c|v2gIMDr9r|DbOcwO)IGoWB*{=;2#U06;Io7cEd#ceIAN`ZBM@Gdh559B?3Q#gx`&!fDj(iq?ovT+'
        b'yAMOzUJ4^oG>J$B{_d^9@@?d)6>J{&e7;r_mtM~Z2g37CB?@XiVP~Y~XCIwMXj3~-G91=l|LI#IEXSYufAd==n$`F~`C0B4s'
        b'^f!=W$w!6Rir0EHlzM~6F@eUN(h6`>;>JYFUR`i}z5H=kJNhT-2UIUIJuF=5p~2kW^m!8-L^%{k=Pm96@gRdIMx}Td|DoI2{'
        b'9qZzjqfa-*~S2#68)w@Y8ntHBi;O#fsxXOF#jiMMyJP+PtJ~F2j%TRq~cKd^!XeF?_utoVDbgY(M`2aKaYdcQ&ervLXC!3WT'
        b'c&`u8}C2&wsu*<ayg_m1TzoWirYa-0t1yBtX)CA8?E@>di64P^++b;Ao%&whn>v&u%b1a8e!*PS2NuEy<H$^MmJHU_VBlKd;'
        b'n>W*Q&S{59;8!qe>p$eggMuXrSYhFgw1>>AO-!2kmX=UX-snoIleqKB!O1G+PK9*0NaQBM`EE&rn~9K|!QR_{H#yX6oy$`4v'
        b';YU4gl76jjQXf)j!QI|$OUGgPSY`rrf_Ll^r_E#Yl2eVI_IDH%{Cwvv}swJx+nf>yN8@^tmRC+WSa@e%$+ERwJRms*}dzv0u'
        b'EKK}xOFo06%<AM}v#ZMi`oxNJNt`zdz`|y~<LS?Uaxew@0X<d>TrV3pP;Un?@-=274-j$d>)$##8ffV53*x5J%s7;Kxwwnkw'
        b'T%Q0#V%j@Mw1~YcCj|XmKk)oRn2-HG9b^BFE{e!vtUq@6z|mflNV~gZ1_FAnSoN1<haY+GTi$y1`c~=tHwh}kaJD@nTY#AkT'
        b'ZA7xL3^rPez~a^)gZcuH8Rpd^$CO%0Bw2>oZoM*>-J2L+}>TR~ER%#UG8KGrjo^Nvr1=fh+5b%(&@R;5wL3)A{}pI0cR>{MK'
        b'-UX2WrBsiR)&YYdvCUd^qX!;nJmWOI6ZB#yYz?x@C$E{GcFaqwRD0+SQsqbIf~{@b;L4xFEpU7<z<L%R)4%QU8tl3QQ#;`Sc'
        b'+p}|*mEm{`oYs{HQIJK?a(ahE!BgTu`FUr@HuhKB0yPGq0y6N0-l$DO-kUpCE%mD-G$5*Cat+1hXL*IEGLL(l!xxT&Aag#wq'
        b'i~IV0!c7TCfDdPRYe0eog}b=kE=X{oVfQV!l25TvzGw$ttOj?FUB$yMAKyd5?PBPi{BEX6#=SVCENB{=r<?d!xCnWtHuB^R0'
        b'|eHp-p$)X56h<WnlhKRfC^8h!}!}Ju<2Z?w=GnFEy-Kwlw>qP#$o*A#o(`KS<xquDV)rJji%q_XZ_j-cO9ek!)nD5@mS>k1I'
        b'ISuDMw=_-%I8W>ySxvB~9us<yu-W`y6uYOvg`X4m;L*?lL37PqtRR|BBm*&MYyzK9f0(QJj<b^rFc?f&D*aB0v+|MAy8yUip'
        b'Lcm=+SQo_~QuJ>_#3c|^LY(b42k3A!X3?C*-V|Eg9Ni&v8z-kYI^-RgNR4+j3rLfsnn)c=}V%CxMHXoKWOrwVCZB+e!A>=JJ'
        b')4lEKa^^!gVXf1LVgj~Tvk2f8AWDn!NA&OkoY&n&m;-P{#^3tHO76zEh4TnF5L+gtZ$r;gP5xcp5dFfOOWbSGswwcmG$!hgr'
        b'^K)hjg5vRS_q;Stk$~#H_m>7vNBI2;Z<@+&3*m?F`)N5#!+_g(D`rJRL<gR$HJ8}QqodlbG`iw}mVX;?+>$?xNB-8ET4Pkn^'
        b'3E&TRQ*!H78G~ji%)6DEqZj@u{^K&q%ICb-A;;xG}OYV=Dnv6E)kH042N5%!AXEtOYbk$FD;>|TW^z>d_1(W4L{;eF<U#x82'
        b'A~*23)%qwYR_K2e0|(#;+S_fNR_$c-4gPPsIngSw3`d43S4S#mm~?+ot1S?7MpOy-ED~oQA#qeJXg2339OZ_pg%KATYN@!%5'
        b'Ka9{{A|ctyu!+Kw7RWbQU(M_R)`ukbE|6*}-tXLZzcV239~T~#^v53W1KKhBLFT?r84l_!%TUHOAg-}E7};%?BtV<HTRq`RN'
        b'4`7wg1m5zF>VgYI=j_O)<k%@hnk)=U|5D6rT_g*3i3sW@fKdF3F-^{SYG<t!|11k-0_?<LB{b_7iYdU!Z%Z!;F+Exp|X`6ni'
        b'bH5nk6F45damkpxuhZE?hB&H2`rD&hGOm*#Y>Vz>A%g(0vADML80=k7s-sdViGJNwT?}HzqdcBEu>-+iV{A(b0uEm79T!eyf'
        b'eP{6hEKozQLXBrRnQ?(0#dGv^s8IpC;TxKLr0m`I<FxeM2&;tj915`t;*2yQg3I2{5L!ZsBHOmjs6HEqy4+OiwWz=^`<E&rk'
        b'*ZFVxpo=qwqG!`<^rPNrDeG$hnscov0@h;7fbTcitrLgBwrEWEZKTa>I|-$GB>#LB~_<uIwN+_}-JJA7>*#U*jO($|GtpEl|'
        b'I0+fQaKJdM&p*Ef(C+K)b-&8Kw1s!%ky*wPh@2DFyntj5FiNYyB>B@GG-rqvCj^TvVJMk-#q%wUMS`H?0uX&NFQ5IfGAlOV+'
        b'k=v%cmfW}2e8iy!pibN1dd3Dng59{>)-xCHz0wI7`T^Ujvvg_VFlZJG|mY}mS`iRQ3)eD@-+iQ#TOoqSXMp!ImlaHj+hC=($'
        b'mDgGX3PM?Et3}9RIkc)fS#3raO@ji8g;qK;{>aJyR8}CmZJsG{-b@(UD^<rRM>9bU9^JG*+k}i@nxx>-qmu=up7qD6Ut<vGw'
        b'9&(`&;SCr^IZ&&5Tq1mNY?L}6-^FD)7%0XZCA-$+u`tTojqH&V^9~nH86RR2TELDv)yVphjzNlvsAJ;ir=hb80XrW9N9xwuD'
        b'v4)**h=(53g9>asAh_I|umO)_N5*sSRPW<7yvF$3RY)&HQsN>pxCGcHSLR^5<_5Q5|~m(sBwBKr1f)#90Rfe3z$ovX0wBT-M'
        b'TyH!r*(M|ySjXQ&<!n>qUrUdFAvRaqpTPObTFkUP$6CwWj5^~i1bU3Vy(0F~?_`||ly;a9|9jQ!D*;N<=xZK+KJ+;a<<6;#;'
        b'3Xz+Sze=alF{rd7eo)$wErdxl99}X3#bmHZ$kFxS5jIf8UBlr!+CUA63zItqw8jQ@MHZDDvK{`e6A9@C=V-(frn?&I3c9o<o'
        b'<G~PPdTWsc4EhF^zl1RSkHJJX3l4-qw+;e08U9dMI?YeaDttGic?osuMsay@y~jhcvL<U53Hw{q|9>$S3(VDQw(#IVXl2uhf'
        b'DtYv5ObkWJN_9^yvyc%l;0(WRg{w>y}SJZ7Xc2<eQ&Kk9e_krhW6j%xd|wlp~Lb1r<XX=lccFmYFb7sJfeRcU^Fz}Esw_d^q'
        b'4Pr-60~i=FlM@fh0T<F0dJ`W8h~(ay+k^gk{@kL2>3fJ?W|*ia53-YpifG357?VEl7HE*q5|vQER?_={>?oNl%c}sk@T9F{J'
        b'xiskTl^0fXn>u~R<Uyhx(%qxD8CkPg{8`j{V$DWOMK^zyMok%q;jqj6{1^6y=np+@2hJd#=GRJqnJ2eP#L{QM`1xjYb!*&zi'
        b'adZk>8F{l`a<R&U#);ZBLuRTM}_`O+&L~fkDWxDSyMt)x{IO$m@CrZe2^S}H`$_@tFFVs+7UqKs2pH`bcIjoBe?6Pheyz~|('
        b'dB&Yp>o?L*ruiR0e@wc5b})q85uqWc`c0Ai$oC|Ry)~m5o^%y?|GKv``UQrVPO?|glNl27YU9t%ta_CUe7{dWk`I#o%cKuN`'
        b'@O|C*b<SOxc1P>*<Zm(raiy?*@{2;^`_0smT@--Yc~bzbuJlLQEVb*y2k`x$x{u)&}hWid4-Pi<xrc<Q6b?hgTCKz=B!bnlU'
        b'}>-r}W+MMfJ5tMa9F7bR;Uf3q2PSdp<Fc5-U%N@9PbfBA_t5iC^V`J_ba$p!RIe{)*b#XKtchCVXt9*OnoC-szdL*cyZp@56'
        b'+<YYjeLwP;yV`K<-vh8r=O2rWN$4RR|d6Dnbwr8m>`sX+2k;JD=}J`{;ju)u%E$(@~88oIqIT`o$9=Uqdp{q<hs3QGB=E%>~'
        b'20Q<|R<b<n-`m~fp5WB>xz~Ru_I0_Ilw_?k3@jZnhxqK?o_wutCiHsy$qwcd2BR$!5{PdZq3J(lAh5SQV!vc{MmyE4IXg>qW'
        b'@jtu5DtwU<$#tA&Y@LrvU%Rl+;aC9A1fqKQAf2nHjCQTzDsV9yAv4xmzv!>Yc*HB1OaIM%%RRL4Fx5tk*T9_ADp^=MmVZJJP'
        b'a?lxEwB(+jRP0fq?D?qytVfg6o@+rYYnwVot&LW#?rETIMa#?-Ab5L_*n|7NH6eJ!*XV)KgnTIg=Tz&a25Ll^o;ZAML-Mc*F'
        b'EeF_Y;sL=iwU><A@eL$~A8q>ANORk~XBNo6b>si6@z)1;jocQ=lUtjS-ro9Rg$#oS31TwrySprTn-`75C~f7wOSM&ZrYTJ8o'
        b'l0t=ICi0qa)$noa(e;=xP^`%2u+D4fBGR4nfvse0C<1kw5$;u_|^5%%!7y_kdW8I;d4BR4VYNJQB!fqUN5ZRQ|NR~v>z(4I}'
        b'hquUpIy?$~&!$?#^X3K-!9}@uiwjaD3r^UiR`d)3=aMR!60EW0;J$ldJXS)+*>uw5+h@S_WhXGHoIZ`7UhNbebT?ZtQhhKA!'
        b'zquA!HJULP`!U>G!!z0Hb(ac<Rt%KiYkEmUqs{k?j_<76&jmfL2a<dCoLqZ`uZ6>*m|@MJoLT21Hwj3m(^0X*@|7%lGVn94j'
        b'kF&~YuAk(Vlx{2bLYAA=7mztwMGYLjj!ULtH^exNt*p>92Ta^T>D5MH{tyPiQHJ#ld0d2Ly>!j6?J~r5&k@Mu)aEB?IGEZIw'
        b'Pn4e}J6bgU+In^W$9spAP@|ueXnerfx%@D#Fcb6B6l2tu%wX>uakevHt@!^b4o<7~L*3DDQaOvjJ6`7G4wCy%qkCMPBTid&$'
        b'8dbc3^?oEUKb>03sqB>P`Teg3;c8f0dO|JS6QY99^$57LzX^LRgOEr{@RzZ&lUa|5ZX*jL78MCfx+zH1f7v=*1X-+cc&{?8?'
        b'AizlYoh1MQlY>wHMfgx9OF|C@)Y~or#yfx9k`7Byx`z`<a@m443j8SSYN~~WCqb8h_8e9;p^>#n~-33r#sg;j0zlgeu<nb+}'
        b'BjYIZP0x7!Pgzz9$Y^Wc{RN4wxHWU;c5UriMc>oSz6;0MF`%JmA#*~VGSlnUfKb~f^QXDus8ul_A+@l0+d9l&-9pF4BM4}iu'
        b'x3rXRoYHZO1Hq#oGS%i)QoJlsi@2)hi*bFR*bWE$U%@|&y?@I9Pxn5u75&K^_#;bcw|#}uVit$l{{i$q3!`)vpgsYxhecO(M'
        b'XTHY`?kHF^+Ei6Cr!gap2Y(b`?h-9RKrvmzv-cKtngSCOk{VokKeJI}SRjM-fPqjjB?s+LwWZI)8*7rO#V6CIzQVs@7lY4dh'
        b'*mXZ>$G_8!5Ze93!-6EG-8!2(I4*_%GHp-AA>PSN5fQ#^`|JSPw|aTP;^q}LY{6N4DhRBQNnsbj$(Q(~pO2L9aq)~u_PE{JO'
        b'G6niMWcu7EgyB35@O{!=SO5kPNs#Z=!a((0elS&T+(4MfcgKr57c+@<w4~D+c@uNLkZLKc{@$iD$t&9-AbUxI|vghW}r#*IS'
        b'q03=e{KqVAExbquYlh3NHT0WRy*Q90t5fYt$dV>x{V3l3KKKZUOZ@ClFNPbAIMl}e^MIgW8G$tNO1oKFAnQ3bNu26!6~l=(G'
        b'SeXgG&2SF{XtTzlIoF0YOYR+Gw(KFD7BSAJ7tF)-&&+{RY{DeMQ3Mt-=z=EsiC;ND@7GQ@8Lm5>m76V#Z+{A?1iF?HaE>0Oh'
        b'q!QvKktwf8O)S_ZTP1;oG4n{g-X3aY$US(%|uPB~BFlyELup#XXfj!8lVrckw^*{bAdyoIjzH&-}Lq^;$zFO6e;OWi77=Zz!'
        b'R~leXqP&KuTsEy31IdMgosOc{x^&pr?$i)9ivWaf7H#pOu)wd+jzyw|pxi|y|Y-Zye#L-_9<@PqL>7t%L3*6t~~1f*{E((X;'
        b'Tb~2wMhc<^w!!I;zjRCH~91=R!SIhXjX~B*Hl#PGF(M9~kgEs0YETsh<<M|VgHy6k)U?@bUWb8xCtOA-6p>b+k9iaUay$!E^'
        b'wZ}oXgvMLH_s>x|gYJ#iSS5Niq$#nbs^mN^VlVB}zH#9+pc?i?5-*Jo?HXd-No(fg7+Mu!8%_8*N<dTLo0#})0>zPGJhE1Ed'
        b'(2L;$Y)-lhoe@OfCeN=C3H&$?a;iaOzd4nN$J0Uvc>50@<fuz0~kVcS%gZ{g*4B)1z!_x{t1s7BK7Ql-s<H*0{IKRJSn-1h^'
        b'?oX=3ucMBT6=Q+Q-_#O{TgYWxrh#Zj(jzz2ny{x3!@T?~OLgX7}HaaSn7pKYE{x<HWzI>X2cj?%H+hvf{nceaNO#@LNV{@(_'
        b'9#sk}F))eVPQhYZ3;d~+E|^5qOx8-<iU(4qias<5WFS7b?R@4p^nY=l3p*r;k94AfR8!|VDxNo2^WJ5z&1Jd&A8vpXA7ZHwk'
        b'kr>|TeeanraRS&p3Ot?9cvgkup=qhbb;{O2raVFI6FjW|<{XugL!HZ@{kPiFPl6AHGg-5!Z+}@sEE>eR2EdG7^-chJ*PThUW'
        b'!~-7W-|}?VGUI(7(sDrO+d!`OVk`)3V@||{A0>;4JP#Euent`0WEU|Tljxj=n!e0gFIX=FGP&Nr>)B$99g;hCQrl2a`_IGTW'
        b'moeUk;{)PfnM4ZIMR5a<esm=G}rN@ny9CI@oFiPYuC$<SNVyYRYdJ67w@tr)eE3%v&wsZph{c=coMaIgm>)%_h~oZC6rBic+'
        b'c~}7!GNz>Rp`<ke*q4L|~CCo^h?wP|nkbAtaH1E~e4s&n@+R^Gz6O9cHcJQ^2XY8`b!Q&CiWL*F}9=<GW01Qk+pueNzO@9h$'
        b'X=$JNhxW&>&M2Xox4yDl-Jk(MtsdJ)&Ke*=-$u5}&S7dWB$r<HofCxsdH7JXJLdkQbm%m$ji5oRGGa(A~q5WVFV3pgAUq93*'
        b'7AT2-J^(>*$A_gOE?U*p5#WnSi%{_8TU8m;<KbpMMR<hjKorZ=hI4TnCA5tUfqbb9WU)|*+t=%(gSe1M`1T~w4G>3}j!rImK'
        b'&e}ze7}BzOzDKpP!QhW2?ux6g8DW&a<Xh#-5%h4s*^?CgtqmyJQMoWEk`Y4^#D)`+i}M(g-r+K^`eK@mq(Dp$r@nD_1V<7*y'
        b'e(5{w-hHi27P=<E2O%S7ELlbIx^PmWk!1jtb?}(xnRgFFDlmK7;y(0O5Pmqs(6}+Qhd)0Pt3?juXQeiTkO@s+TFIhGV}({1|'
        b'zYIl(|Dbb$Imfx}VBog_9cMop+oqOFsgLrr_fD(%f1l(%L2N_q%egX`)d94loMT<3ZaJkJ*Md;b#%G>bo+_BLqCiZm;2-8NN'
        b'n3DnNJP$owHcYRECl`JTqxfLuv3bB0%I=#VG>Vv$&f9)=i7I`LA^&2Vc!pLe6$p?(PsSZ9ujjobx9b<9WVFmnWk6q4WW99)s'
        b'-L3T%TAKFP{+$2_a=iID%*)9x;)qfpJnXU5uV;Qfi^Qa(7zWF@E>0Bg+ew12dAGFQIp+je^b5aMZh@{k5zAw9)zLtw1m2dVY'
        b'(xJ^bbUTo3yYw7jXtF2iqITfJ4S$e~MRptOp(igD6B2pTyinQsDLv~YL*g10NwHuwURq-nxO1KvWPj5<;ugXpB8;uEibqlJH'
        b'1!dipHQ2@7_I4F6lqN=@}f)oQNT3;8fBReo{06Rcsjpu2mUW4eM>2}>WOYH@OM1>jCCmvl`?&*bf|O1{sOw&!QvV5;R~6gHz'
        b'y%g!ftg`V)dpmaq~6+R}H1!r<r_+`wBHXre?*nW)SW=@8Q!(^2?)D?>7gxqLkP50aPFJHP`K-2u>I?d}}$cwI3;ZPR4fZv!z'
        b'D043#do^7b*IBEJC{Gw)UhB*7im<Q!sTf@BYJJL<)J#87)%OS5yIG1p(hb&ZkWx}QbC^81@i-+ss-(@gmc`Qse)YxHHN%R*i'
        b'4kD&X1e7$)*RngZ!?hfu*$2`xjc?_9nl8j|6iAYGMkYq{-MM6j<B~yxsgrt;cLLr1q87hT@M21wqdvBj7KF`zd`&aAL+2?KT'
        b'z1CU#z1BH<-H(sbACDqPHSaKc?fZ6kQWZGd;(d>roR^u#iZ1W^ivx5mdfeZnGN?iSZS-PA);V@E(3D_&nZ*VmaGtIbQy;-&f'
        b'Z$DUc<^Qq4sx)93cjDE#esOx;q#lvq`(;Svcc>AGf!m*$An~!Ug^R@Lsx|B6{d6y*s$k0e*Ih=26uB$dbf!zYoUG0kFXD$7f'
        b'Uc?mAJX%4@>`538ncNIQftzDvY$H+V1r0tKG{4bYDha(5TySz|HZ_BQLCX27z{y$&ZpKKL#`~(9V8m)93x92a-Nld8d#(28N'
        b'hk9XxM5jQww(#HDtA5Fra6e)ojX!6}23kPKy$arCH;(A$v4{l#Q1u_#GL^HUCDjPGT|nwir>Yxiz>kz4y7BH=|`dB2GioJv+'
        b'xB7py~Bds&u+p$0}x_B^v@dY*1ukdUOYdCcXB~cPBfnt49uAI7%9`l27r#BEU*~sj;@Ze9<SrVY!OA7%@&pK_V95l(0;lrl1'
        b'YKZmfmXwvlJkZ`-=hYK9L664mZ`QNs-rR;mPgRbz?VM};Px||ZDCr*$oza$M77-vLWCw9SqD5HL_ZWW-?16crZtPD39!XgJ?'
        b'e*kZn*;__rrIlV%tWzpL7NbCD)2mMCU0jKpTA2apw)->My%-sNl_S3c>Vz`T5@B1aX$U8DEjNSomAhp87|C*G?Do*OCF&-5<'
        b'?zEv&YEbAq;Ilm_o>Uhk-Dr^85GSol*r+g_jI%{v`--?B_l9-kO0KMwu?v^6AJRFwNe1psl~32~ic{>o`}!fzF7s#TnOZuf`'
        b'EpRVGbN`mJZ1WQAlz)}S7!-J)i<R1<NaJQAOjCMS9UjpS|bb$w*+fCp-+DJ8$lr?AjR6m-7M{PYh4oE4inO=7N}zL->82&P5'
        b'kQncDOOFabl?0{5;U5TOVylunGg1mFi4p$b_qFmkr_mWtx88Kuk;SlQ0uZRcT#1!y*qs)tZ41G1I^_rW^bLx`{G7dnHf$7R2'
        b'2oXl}_C=*m?_Ddwk@<~L$F>|T3_NCBDrgzqE{-mD1YsOBl|ExB^yJN*nRy&UNn)6MLe5cs1~2lKMe8_(mXz5VTbXM@A*Wxps'
        b'GtEoFjIB?=u5rs48;L^HNChM89?<6Vr64q@`ot>ai)1Gy$~ZQeo>0hJp(4Fs|R~eLa^mQJa~@2xKW>5ssa~pdx&Wtd!hvjxo'
        b'A|)Z&E_=bk_l;SWY%PQr^U-^;<!btcPD$lYcmcB{66n;K0D0hvTm=^S7`g3(me*W(-MdI_M?PZ%X&)rv?YE6vb0`f~{9aClT'
        b'ro<hq>ia94#xlc!E4zt!P_t}hJq9Io4N@GH=CT>St&6KWUg?0d||iS#gt>hoQf4dR`lgXZG?=sK^nILdGI#oZf=p<pI!?l{W'
        b'=D^Xu*?KQMX7NF03W)k(06IgObE`Qor8Vq*FuoiA7b|Y}EV9Fup&M8Bn_A(5K9WX!;qd^Ukwq7SBY^Y%$frSQ=cl(C;n|qV8'
        b'%H}VMnM`?Vpy9*leUQ<C0hp9{Vw<wu89;t5evf-k7Ygdzj@@FZzs&gG>J*$S5)+0d$4YhK{GV9R)Y@~$IDYjbObp$7HyG8;g'
        b'0y!E613HiBG&```(1MsAd3IcT=*tYZuC<Gc(+>bChai3wZ{ngckXFWD8jWNaK@o-Uq+A&JA)-GDAg(nh(_#U1TmaZ?2o!F?4'
        b'aE-^S&kO4HivbEicKdnC#@Ea2v;~TlfUv%ZHeeYg8E+kZ%{;`>d^(8L9k$sXE}p16l)#5ub=`SPEMz9_PPj4_Kk$r!*=ZIG`'
        b'WgS@mX@I0|7C88>%bXrref=CE4aGz0%6-Rs0T9xO$>fScF%B8Vd9daBMn1H`UnQYwn)9mu(w4wmuOV_*t<!aJMf*+6s*^{KM'
        b'>#Rdi2nS!5LnX*ytj?na2`GX_LraX=S(Mhs}38BYrP$|5B(|ov`yA!1AtljviFopv``__1T`VEc$E+xGXb0ji@`b(j+KWp@`'
        b'lxybX1)xZiS&zrHDFv6$5;lHhVWx@iy#t5_JaPH$dV!iU=wQ6QKEVChx^q{Z_Y)|^qya-QZO9gV@faqw=_rH763)*O{vsiBe'
        b'OFqzpLkI&b@tO9W1vX+FFNfu1JTv(P@|3!C%L{ee6Y)gM3tP1zte=ai7`S+x*yxaqqo`ruTJYw5MMepI9oJB`4MzK)=^UlvS'
        b'7J_HB*P1Z+oAFrVK7nMz;vWx-tAW5-c2bB3EWEiQZ?3q!g3rA01CZNpysztIv7`OJ*Nid4^6fQ+Umv5J#5wUb#<0dcFd;%5Q'
        b'tpj-ybDv);MEwCh-}>O_Vj4;{5f(gr4tsir^w0|~K}9sjj3mkx6a`(*3?e{lX*lnyB3<|dZ3M*jsQm-sx98M_28#vH43c(0T'
        b'G<AgyKL>~uTrW?99#P2V{0ZA3y^NTOoAadpU&-VqUJ^$~SMIQSacR*(zS=WeCzDb+VBn>0~m`~p14>?lE)v5Zpz3MA9_<b(i'
        b'JY$Q+LXDAfr^~hkK?>dR+{A54so~RXYjV4cl&8<-rFt-~BSF1f_F5(LCP#33ZAdu!@+Af;%jkVl_|@^??o(3sTyq+Wb~CSvy'
        b')<w3$AH@jE8?}g@0iGl#Os<(EgO)WJwMb9d~v!9k(}0?kC)!dqGdD3_;ibR(rsW~=u~yYu(XZq3IPh2;>T$AD&xV5JLAm-9~'
        b'nCGS4-TAyH{<%PBs04?EyR%6@1Gf{#v7N7K2V$1>Xpa9InNHpPBmSzJVwV6oyWE&B?n_UMo!PXS$6e3nhDbj0B)Q>^Qp!a|A'
        b'7gF=hJ|{=`7QA=hrcU~VrmyNKf>D)T|Jk214O%6B%1(_YqKys?TU6Q<1EsbnnJHk{uQa37C@j>FX<_Og&c;VFMMxess8yM5g'
        b'K(i#1($ZW!Fh(AEGwZwz-AEXYW9uGOnoalu_)lls`(X(f;eSjfDJ&O=v!@)A{7k`Y@0X#UyJdC9ySTe)*<W=*cCA}p0UYTHM'
        b'bus!j{JQ-LkKoFUfhyZWI!pRHHLx)j-Q7EOfF8+QQQBpH;SN}+5O19ucGm+*<_Ll3vaEQpU~kwb@~|xmE_moZ&{N&S3^f)vy'
        b'ncVZ+6&)X7vEcly}`hfWI1W1vY#LBedtK^8cwA}JIq*{ZMY6gV3FjTDDzFnI{0OD&VQ2_6EontAP#ST1woQ|-errNSfEe}ge'
        b'9KD*Zt3$i*ItR6eib#*1C1{ed)me@#ds+cd8j6->hL)G?e@kPnR+llB3-@z`iiL?7%4z!iK8S^YPZR?5{5WDNnH%e*caRdsw'
        b'7ic39m?K>BX!Ss%U}08GL=Q~EgYvasyn7{l~Co)^ifeabq!<_kWw7mBJbN8&-=(;gF>ScQe&o%=dm+~R;zoC>fsJb?kQnGxz'
        b'9q>=|)PZ^$HIYI>Z_L-jk$N6nCFcMVayT|rA^1tX3Wp3mj2Xegg`5GB%XmuMa^#-;?ktlwIP7{L^S5{8rNK~jzuIxDGJvG$q'
        b';(xF>?|&FZ8cb7$M-R_}+^Nq#B3#XQGI1i@=_l&{DdJdUgf>&d3y=QM%7}!6>y;%kU0OWz!wM=9&s`5*NV7qo%l0PQ%R8tcp'
        b'}pl7-D?~jaBM!Uh-s7myk1xW!562Nh|k_5$h`I=0dF5>2o2gjJ?KkCgsj=dt~l*Q2AEn4tc&N~Lqk^N`IS53B%1Ri_qaTD*u'
        b'p~!(B7N+pQxc@;p5JmB}{mbHk`IAl^IajP*u9*5Vjy$b%TJse5|wLF#8awTxPDb<lVtQ)Qj)K4bL9=fcz`yn(w@hfja8UHHE'
        b'K7aO7&r#chtxhH&w0QGR2hCk6sn?L(ZzpHUc5Xn;b<S@IY;Kk>Va5XyB|N*0~J59!AWkNsq|rbFTx!Wh2^B4F@6hIfQ2g%;>'
        b'`x6X-c#2=wlfRwgblH8~F_dQJQCk)c1dRO(48;WKRds5j@>lWb<|B7w(j!y=_(`hbnUi|{4=;TBz{)B~6QTkmv%LPnE={~$+'
        b'x9P|{sL$`#M{Nvr<TD#OT=7#N53+i=Hf4d9yyYoPJhwZa03~nTvxcLuc>P5}QpK#8*xQ(3iq<J{s^ml%C{_mFe_G7Ky*@3HA'
        b'iwRAmmr0YSX7-r@Ea;h32`3VCtE!1Vcz+0%%na$4LafO?)JLrzB>j&2YgD6WBcXE#g@kB8J&`#TtSoNub+-xCrcD5kinve6X'
        b'DwGQJLGt4lMoD{lc&LIY0wc1YJ9T4r(817Bbl`?FQQujr>gf>NIe(oGYzAey29Ly-4z?F72|X;4I9hM)5+c1wGTw+h4H|xe#'
        b'NL(nCW;YF1aPsftseU<>0=jq-~Sbh^k!V&8ie9UR2tt{LP?jNYW&zx=#ejE*AZ(JOIrA+(N4)j?VQAi(s1>qAx5c?w5@$hdR'
        b'>-HRonYeU{xko%;Os_krj5NK@5o;mxeQNwMTB3y!Xk2#E5trp{twOW9(rClb+eL*IKQGYbgXOb2*;9}sF`!$AQ$Yqy<qIP!C'
        b'BIHugJt~IhQLt>l{Jckxi5o)PYK?;uxO0JNSmWR!>tY=8rZqj^z9tI39zyq7ecG}Y?!FK+a=vn9GlU2_&!5u$H4LE~aiJK`E'
        b'Fu~2(BtQF-Y|MpFSGbOp8_IRvey57oE|AuIh$A2CkS?3*A<NVl(p7BDL|d4xLv$js}wM>oZ;j4`0*ZoV2exHUR<yr2SW4*m#'
        b'pV{^eB5f56eAGM$o<gOA-CjMh7#e?nMMkntmp8jQHyJ!&@jXpq_B%KgPfVp&e5O!`>K_KsYyiZPfla4l1xRHfeG@dp1CkYcq'
        b'R}pI$+Nvo`BimmWhq_H+eW9iL3bfYsHN=6d}S%1bHsy}Or=L)<9gL|Pa!3+cL(%DXBiFdKll%4?|;aWX*W8)Eb_KN>MmF6{G'
        b'w?o|dJrbfkfe8}HK`xgo6S|BVQI%xz{Mk{xvt~~Pjheqo_8{T1sx#jM@S+;|P@>#*}=JK=1uaIt;zPsU2UmALH&t5?sVyg0e'
        b'SmE{wc&EK|x@Jc-6A1MB^)^rEY=j~4AE$1)Uuxvy4o%M?{m;~3miHiGSosnU;J0w(b{+5I0%<Q*zL4|uSg?HAUs~#7p@Ue(o'
        b'l)i0QinXx3bAKYsTg>w+o=28m|vXovh2akxeyF;squhN>A?!9PZfB*1LeaYt9b98`4L{E!RdAHXPUjBP@?ZU@_dm4RJXngKV'
        b'gaBK(j;V&iJx|Dp=SJC_B^m6De>FJ9?rw)|_hgTJmifLog`$V}dtYR;1L^tf$T+s~V-0Q5^qlH0y+g{3>igfs_}q<k3gS3~O'
        b'm33DImV_hgh{+fHN4TY63eK*#E-uOB5~5&I?;;lrD!pqz6_n_EXvYMrhi3pcs<WsEbzs#ieejnj?<kbl0&pBmbW0sYotp0_H'
        b'8xglG@>0(JdDRsbZPb5aDsGCx5|MT)<y}(oW{7!~rD?dfCsp$x3CLoOa$~Oysp@tk!JBFzpo8`c-Xgj~LvNaQ=31^tu8s0&m'
        b'L6y14VnjR?REZV4=W~t|flc$QMy69jBCJjl;it1b9atF(ia5}X1%pM;ZYB%yPg2N-wu@{L!lVuDo4MK514Yc__d|~L_+<lRK'
        b';GH^diY1mcJGyZfDTJ05+>+Q;sx@UwcOOZalj-#9Ezzq&H}boo`<e9T*ZNLmw(QWMn0CmIRE_#fa9@y2}>B%inDyrQC;Uz%s'
        b'Nz9y+<$4CPgtA$-Ct4ke+}-p~EsBU5F>yGt%wBB=;MJ|5e{P^0i(E!gEvB7*~ezXsRs!jDi1aBBeJ-r*zcFDd3}{7CF`VjR?'
        b'eqpSJV`jyPc0uP(4RzX1;}C9hiygh@O**!MQoKG9jqm%;v$!oHuOIaK~lx5gaLUmS#pY1vVJl+rQd;uEG~73j|XVyV9A6Bcw'
        b'^by8!ep8J8qd7u8!f=$bCk$sO##Lq$Mf9QiqF8HQc|9rfTlPVj-cI90<0U2&hK;_%7A_hSnSI3k@kp#)Jk6KQ@gy~B`zm3c$'
        b'`M^{6{FX<xk4Oysmte@wAF`R`LmouhwRXP0AY_3`YwQFwJYsTumN$m(gQxp0Tz+t?oboYRV6>utC|o@A?fI7^!4mTA?GX}Fc'
        b'yP^2o@E;$5MY8C8C*I)fdQsy+H$MuA$GX9P5;sANG=L->J@vJ?-=6&yD5^}F+vCnkEv!}w^qBOAb7B`{!;yZ)xY|nH5Z0O2d'
        b'O%>aO(<X8sLt3^2>39U0Ske;u|}fzY3ur4mS5*IPV*P0l_7{Jn@{5SoFIeUDQrG)&>k({IZtzBk_6_1}4Ibcv{_(QP{4WLL4'
        b'aP!oqjWpV%J)ffU2HT*o}!g9X2zjV`{fttcE|ZA$ctsA63=DwWaQ1VMdX1V&v<U%C<BF#yNODJ0sas1e#(R?wy*6AY~0&}%q'
        b'`o8ko9teSzb!3QDmLDyw5t8@zc7iWW2`yS>kvz$Nv7E~iu(ymZbPFw!Rtn=r)$C3%l4sf|>@8(8fegYC)lb1728~iVvzuxL8'
        b'6-Ov&;uBoQDKs%S7hZLY7o=w&J<m&t;zi37zV0$CiM@sc+kyMjLv~G@fQ34P1%LG$4odP&S#31(7*QEwoQ!$AEkBm@SG?b5x'
        b'&27l-~a^=6Ej>aN*JN0IaE1_1*Fy;srp@*wNf;X%DUZ%`Z{%zRrd6-;6~$Wd{~+m!k?(A{haT6g9JD@@oET!!LmxkEuOu27k'
        b'C=eb*;Gd2rI}dvKO{9>|ut{ADMNJmh4r)%3a!Q-vqqbpwHUzWA2PZ9bVL~RXVWU)-whRuE9|<-Dhv}g7)2<eaG=yA?WsdEm9'
        b'&Z7amcsYs44L=4)9yOCrn8ZlQL$tz013DL*VXRjxn+k1>!-cD#asjF?cwLjFG5^{GkEm|RSrl9gXyZSp~YEbY5IU~wcwcz$r'
        b'61;UBOw9Ny^4mj38khmk_iGw$~2VUK^JjDdPRpKeOioE`4%vPi0wqwqRFwp$)vt~)QHv*dGPX?6)2Y7&E3#(tS5tj+LX=sej'
        b'bT&#uVpIKT`E2<r@C|%o&+S&v0$tr4l1;Zr8UG73l4tDNGkGMhGdtF)X=YuYzt-Qm!-#qJMI!>#>gI8#<jd-Uuv^tbvviJ1x'
        b'HCBKzIA9)6^10jzFS^VL7^*bjBre7nhvFrXmIhrG+!Zy^t~3;=Q{0#c&8d#9+!CqabI^OJWL5i(72s^La!Gsco`tZ0DHy!Re'
        b'>C`(`7|Dp}Y(HAI+PV@g<Om%vN{qeNI<uf$m0IGlTJ4EX8Bz`>r)05Z{#Is${i`3Cf4xb$*gc6hV&b%Ft46(gykY<8hIvX(('
        b'S7x5P{Ae~glw3`P7LC2bxistQH^?J^obWqP}Tt4NC;>Hf@=uIJcD9^<d9p+<v&%)B5P=a`q|M+tALdb?HcUqH*9H{J9HsJ6j'
        b';-xo1s)80_B<!$1a%6B7BSit*a<;G7X(7M_K(!4(af*&*b72n>H1aVn!;^^CNk@8}5nL`Y>!vJ9$P)nU>2?T=_orlG*dOeW#'
        b'k-N=f9_|n+_H8M{-armvN{A9252A*-0l6mLL#^ak6Z1h<fy~&*u6%17HVOp!zK>)+3?x9fQ%NXu;SSseb+ku&=d<HPF`znSp'
        b'QP;;&In_teFwT8($T<-lDWtH2T@s|S$5ch{X&C<0n^LZ$4*8FAy#<Vms6Fx;NBIsMNlbY5r%PhZY?l5mcSb<&5>73hNPf97O'
        b'0nb^*X}_h18=q9~ylB5(A25+ioQO4#q+pA}^@2fM*1YPyU+o2clKM*(Hph-S#0h;IJtSrMDT_K=^P#y&aN*1q-ZKPY6<L2zL'
        b'2t{yv`5I3zmKO)9{-7xj*obe<~343l^=2ag|irV|IAMgfht-<<^X{K=~{(}!JO;h-|Naq(x*QHg(9toU3=4sw)=0J?X}`n}7'
        b'3&_TF3;RfM;*_U<OBkIfowkaJSf#{ikwaD!;{a+xscu#h7#q6phDjfFa`IL{&5EfQ@c3hOvCFQ|(>8;ZjWsX{JaH5a)G+$A7'
        b'ITHwr{&2xzbqKSL#4z+@$X4|j4zyyD>NeTk<UwDJN3p*)Ux>hfXSRbt#ScaDp=9q<;z`tibWkULY>(RuPwD0!74<T>K?3iil'
        b'I7br1bB{Z;VZ~*B!KgKqk%#_E&^x-(!El;%`gb~s=A8CA0$4ZC+V^8S=vV&L<WWpsh17cLUNSqQpK&K0uaZ0L^AWN&1aB|*?'
        b'Mc)LysEVd6z2jY2N%mcQzscqE~3Z$uR%M_-An&B(znQ$4IOm^gJ_pCDlG5@HSNA?)%SYaT{#!{+7>-s=VETtb4K#&mEG(Ev8'
        b'-Gxp06HF<6d%>zB&;cUExjKSPjdo_%F4rw_wusDT5^$tlt@b({+G=IK7Zj*_&M3YT-NAPD*rm|w1}Tm@hmS*-l=WUo7N&Soi'
        b'U(dZsrzZY-(q|g@kPrEa<J9hwSb+V0usqrJ9C_$w2e!AUvlDi@qH0GN8rf~h)gT<c~H}O#5p<i-JNY)U1^6|{q5)^b`Z+%fB'
        b'XBG~DufFdD!|_2_WZ?Z(!SOo_>o`cNoQKvU26hnUcM5ftwxNb(qriB@>%Z^-@0LD#x6V03x#X_xw!iy*AW!ea%3NtK=Xxw#2'
        b'io9?7ugto=dkudh3D0k8p{fL$iBI_<#MAQ&xWbZ+r|^YQuidBNfzlj`r!ushNu4TQb)ZyShBcqO97mACp^%gO7jQx&^s&@A+'
        b'Iz*bW%cUX?c<#%<#qe#?dz=piAf5icJ&nLg<`tGxHWN>^hEt8jpz&ehI)Y^GV9?@&}}JM#!W31&kr<Vd$^Te#tT!y(}BSK-A'
        b'!L`IVFIkw~`CP~p2FT8N7=dQenZ#DE0mOL}k__`<IpF<eEA80<O<m$>rJ&E%>Blf6d7!JK5B4b!SjSPRlG&`|}YJM%aCbQEy'
        b'lXZJRE+ko+gD1^qF(zdg7iS=UtD)g_#hGvCum8Ppt&x7XPuwMe^<-*W$w)4$mN+R}Oe#GaMdd>EL@CGPYyL-DMk@?0kpy@rY'
        b'dC31M9;O5Mm`vxInf~q_sM)oflGXbg^Kl!XdReSXs`qQsf;4r}uA}FY(SLaWgrg@<{u+<K!n-GPUu(`V$UwZ(B-gK9L0Dip>'
        b'9g=w`xG_u$~>3fkLb2RC)G*Xncqi}Hv*BOwv2a44j#V$s$4XC{XHHWZQk?<i8k=9>x8uCYaXH7PI>_B<AfK|F8TqNLem$|!Z'
        b'#QYmwuj{QOC&m_o0Q+^i<d8>2bpPk|W^vg>(GJ0=P^3R?~h+ML>GHzh*M-Z3UW7--pYqJa<4aw`V!dyMO_5%|58`w!OlmU0c'
        b';gP46!1V~|=ZY768F|NnI)L{Z3g?5#vJB4bqIx4S0-B7H9}-2TLhTUX}%*{{QgCY3PIv3=?StIrS$X2P>ZUbB@qQMR^w&wLc'
        b'8U-Li|G8H9kv~=WO56BN}a3wPAhl7cm6)6`RV?8#+G=lPv#HLIVnJ-YY)9Qa%OzFjUMmWIa%mzRDFV?hhbQ2@!&m6h&TjwVo'
        b'@?7C$n^!Fx*d`xvK3>kN1GQt-nuRe<c#z~bOG{NB!Tbv+9%mDwg)he;u4ciZ%OC{vlTNP;cO1rnU4wH2->2=kzZ@Qsyhx~<S'
        b'MWi0@_omPXB~n2@hLbh+El)EWp>u9L>w75!Jy~<{-qa9IaEn%PxRJP6NW>&Qz>4Fc%XUYntV^xPz<<iqkXQOq3&4+BKvft)|'
        b'nMx*lP7Hx|WnTZ@x-=DYsW>JvE`^fybwxEWvVbQNY9pL<zAnd91>CN(E;4O?Ek`SOuUBoGO#|F2-gNz^6ftRd2I74vo}HSUm'
        b'UsCZ%7Zcl37Lr!Iu3TgbQrd?Av~QY%dVIR+V`<M8G3yMr{GIWP3g%np*?zZS`5xWcu8a<9F;{nNVi9R_i|#QX?JFhVS<E}vd'
        b'V5JsG0VyV?nBqMCjtm;kI<&kcYHPCiXN0=JE8gUF6!c+UjBm0tVh=?wBSVAZ62RgLs&cqxs!+>9((0R90{kJ}Jut7(spZl$V'
        b'M#6?f!bCD?=38u}8iZfXc5EzaHh}E16JFszeh5RMp@%wCygcS#j#Iv4pR<4TQHJ#;=Bt$u<$beD7>3^qUf=QcJ0B8`3p)Aut'
        b'=f9h#*&Y3j-0b*B|X>Xc50Sy+W4XUi`|YCOF3$2ud|DDsdGnwE!nCFpYMQ!o84_4FMPOM;hvZL?Yn^ij}WYj*G)N9mB0Fc5x'
        b'-rV{iD0WNP76ObC~Y$|1kJabc3e+lYLi!jaqSEB8@EqF#D#Equ<#GvgZyTit8C7f}eHhM6-=0!(TT>h_vT_n3)lQSj&3qkwy'
        b'7Fuz1-nUZA}hMZ5ELN^D2AYhp-Ajo{loYZBP?b(Yw}j?#y*W5C&Ur@4~x7tDrrp8FQXV{>2@pu2|3>Sd1<Ewq<Pzu465rtsH'
        b'sAZ+w>$e;;U6yZ{(Hj47sM|)53K5Vo`oe@abh2E8USw^V|C}$j5*o=OB5^}9iV%`sf^vj#PylWajV$$LZdA_QQ>k4(nUW#3A'
        b'US@}FAvbLChv;?wJEQ#r^w$ZIA;Osus@Rxyg-W_<pRJ6OvSo*lx1^)>?qeW7yZlkcx4W|cPauet&A3vXeV$<*>95J`&~dw-N'
        b'J$(bsFLTNDfwdEWHq}^Gi<`Qguz4(VaxZkd9<j7MA*ogm=|Ijic6`LMa|bLjS+A^oPCXX;%6ZQo8kJ7JRgU3pzoKi&rP)r@j'
        b'-4-o<Ik43pF^0xo!1+b}wihrz^UiHO^f~6$);8@7-<qNEze;m)&V6JkWI<uHYm0^RGDL;HkzYuLr+>5m4zlneNceyaSBuJ{?'
        b'u%>vAn{^fu{{@Q=Chg)>6}x?O(`g%LIHuOn5c>Cwx+lOR296AKDo>Gbh1uT1@N@geIb=r~iO$8c^DgLE72Y-K}=A%9A??LtZ'
        b's1B^UnwdX9zm<CsL3)iJQ7gsb~v7C0ZwQdY%eW_8CPx%4OdrP)rNZVNEfz4hHT41$oSs0bh$c;w+Hp*cRRqZ6eMDeWT{bV)<'
        b'#Kzb`)We1AUq<UYhp70p#M6MTWKql1kwgY4j`M6YKY?P<3A~T_i?HLzF|gwlgLR+Hk7FC`Pxo5p)_wXkO=u1YUKsg3C<2)^4'
        b'R?qkY%v?n{~wRMDIg-yx$W0^kdaJoD*1Q~hq}|}4X}x~QDH#xW@&g@k&V#?oz!XDW6(ye_23HeH%6uF{3dF_R##!<&eoqeBs'
        b'~r{{cf#veYKx!$6$j7u8KlT>H|B?+hyb(_dnZ{ZI!)el4uMK_|ZO*l-Z)Xfl;HXfwXe6zsxVtA`|KQ?3>^8tOt<`XJzMWzaH'
        b'ETebXNjc|v?yfjE8X(*ChPYE+U-s$pL3>L|%eD#vL3S+b}R8?957r?&rIS4eU+@^<*XEiCZy2)g1cX-$fMcTaR4NoZDwl0iZ'
        b'>-`*y*f5q7D*((oN7~3%aH>#nt#YfGz4Sfy5!S{k{+O@~Wy@6o$(m9(>3G;WY(RW#|xh|(Kq+_5f;738Ds^1~f9)5Gj6H99p'
        b'q7H}dp`TF^-{48TUuzf#EGo}qq2%L-!5Tb?0w-@8Hsg;hAPLRK98BuA)5BChXedm3FoA`$DQD*OHClwAaV*P5Kn(FN<oL2*{'
        b'yN<C=~#5WdKwSvTDw&AktY6i;}=A1e}0z#7d6yxjc-0_R7N6-q2H{BSH4oisAWw&T_1_@X)+wzIrGk00`QLP;~n$~f<P4!FM'
        b'RFh5iW=!hV?J9TBt#VOJ;mIcPN5LdT=Uti;Mpw7(s>1wa06zkxIakDzF(-KtRw!ozL8x9pmh=;67OsB*JQyfs%w+>v2=*jg)'
        b'iPG14^j5z0qdZ2jg7`zee%T~}&s0}a-G{9%=!U_xRw4*Sf~qbx{!h}C(Asf6>~kZgXS=n$K+3`}#^u*%#c(Feb(7UM1!KU(O'
        b'GfBl%}Q@`vw5PF&JrFpj4*cb-ttMxM_)cg`5V1%KIcl8_*{Ojev9|+vWiL@)e+_g9_i{u1;voaSS`l}H5d%VIQs9F|5xUOa%'
        b'w))wM^gWSdIG7;{*O~aDLsqq9VfotWmX;$^j9`kqN*M1q<6obaQQnh%xTR6-hG_|^J`rQ8_Wg$bx?m&1PQAYhvw?M<ic4_)C'
        b'E$ueiUZsZyO+WVUhfXzyPuolfGV)})UIt<Zm{X!$H)8D4TA&^Un*T-Xaup%bu^!U-NF1fdv!|7b0C1c_xTgDZ+Pfo)ti4$^E'
        b'MY8a?0FV;bm$8R6fk&?LIoW2OcQkFEd1ta<2xu*vq`OkpmlW+#X%AeZ@9_U+2?PRo#f<2VsOn7yoC_>b(IC!zu!1J-_q3SIE'
        b'r8&`7%h$@5-brZis+C-^f>7eD>PhC$RfCoHbLmqN<EsfUke>VSG|BrR9y2=zKl{k6{w_+0sW>lM*<tZHPA|6XBW_;t!WKT{5'
        b'a5E+x}<_m<t$iwg)!9vh?L(U?+qWXGs$20I3(_`J|eFhKBOM54tJplZ=C!$h%q3`<k@qNZa*naGEe$9nm#4~NvIpQS_C}7V*'
        b'EUlcrgYcu#pLp9W3DE5sQoN>qy8f>|8(dn*OJ94p^&~Ysj|!;WU#Wup%cUm{e6mh*zsU}Q40b(Sf>j&d-%OlkulTg|7(C0Dj'
        b'G3lXnV|dWmqrVv2U_c%nEr#e=ko9pE%=+&R?uhJ;UG#}_l(!kPb_F;-vINIYL-w8@;r@jHDCe*YnB(<Rl{63fX*lRw*=P}A_'
        b'U5`z36!MkcRvuUonnSNx;A~?sCN|FEs|}%IEb|Gz&wJR>N2k>dax-DgNT%@LFxiy5TME)dnyHtDul<tU7bnC7%Gw&FNjmXUs'
        b'A1VcfVHY12QBm~E|@EStIeFGqZwiJ50R@IVl>v{YI43y@-$I6M8&g`AVj8}zx9`9Xytm6TLw^Iz%AE-Twur%Y2E5c9Z6?kc;'
        b'dugSY{0Nl?dvGR18b|ccW?=cmd_in)Xo7cCWPqUKrGbtiKwaBgC-Mk{)sDZmN<`SE*B`MFARmt=HC4~dNN*>Op*-|d@YZm=|'
        b'uVxA0c09#W#O47#gvQn9DvqwQ17R>IZ2Z@}<-crSb!3u-)tVrHRE8u*)@3ZMn=Dn>2!FdnKnL8JOTP(j)%{b}sf=q}#jHCuQ'
        b'^4WYbEG{88U4_p>Cd<y?IRejhAifjtf+V?O<v@Pu@ca6PtY`)QRAQ?AUCtDfb$thswa)v`-RZ2<Mi&mH6{}BQwOLDXXSjl%;'
        b'><URBzyE={`Kf(>K08nt5FiPQ4gj&S);jfYW~00~d)r=BOL1UAb3f#%tPtS?#a&moHzfTkh6SL-%szZ+h#lNZK)*JHJ>x-)l'
        b'j7+Mk@d*j61yiVcM{Ua>c>%0Z6x{!@4S8<`+n$LLOP9*Y8m#Y$wfyEI`Sv|y~dOrZn=+G?Tm7aN^$AQ#buYuKH#XWeT3E62i'
        b'm@6JVSjA)T_#;(o9dE4PFok;mWv=tW7^c8-rR4%z5i2mgOHBvlG{?u}BNjtqggXg!Kn>*GgcL~?8y|iubVPwmpU2(^_HzDn1'
        b'8ZA}NhCz8}Rv3p0i9$Rb&9EPSd5{M*Q~dIjuZ?5D%JlN3U9-V-Xhn90dU&YQBxxOPtA5+%S3%scnFSP;3O2I>5X+TIqqlg|q'
        b'xkdAsb5OCHH0?Uzwd`fN?Vky(1xns*7x$~7Rsvugo<CX8w7HYGJMAy_gWBSZgEqWnUfh@H0Uy!yduO6Zu%w$Y5vMlpc(PjGW'
        b'N4M9_W63FjQiFOMuJgzu6}9`qDzc!;fB7)R#)v-Lcn`xcT0jF#=RA5j+wvp5=om{5NTXyVw!1jb*P8xo0A?!L9x7+irbT<2A'
        b'58vEiqkFS&K-5U61BV0|PI#0izcPm0p&3mM>$U3!)SQ_cpHp`)SwoLii;E@I$wn~rPqduk%wf1JXfDi})&_BB><+x=e<P(}W'
        b'`H&!N;vN*u)ewxkJ#3pW(f&EAAl|?xm_Fo=J_i}OVmg*)2aEkrG+|v+51lRhix+ug;2@$+tyX&S2Ey!gGl;7>JqXx@sGrm%{'
        b't1!q+z{-Bc(<=Yhuh9#~2O3wfy`vb2KhMRbIs7$hgBKM?vMfG0w*c@f{`KwD>)jg_lD3Z(pJ~BU12K1NWOU%c15n+WkH4H*v'
        b'=8dX1nz#NZefFxD3J;77=vf)JDT{ZEh_3Qsk9pyD94i-g??czx^)KHP^_0p_?)E$PT_2_SDrq@gY&jnF{>}4JkW6Ec7Swha6'
        b'afScuoZeedR<7Lp2w1b;|42A@QRQ-;!4i_>g*u*=0iWO*q|&&e(5RChfe4gYg?pb!0t5^Gw8^Z2n2)K`R!b3iNZ+w&6fD)P7'
        b'H;oQfPw*Pl$Y8q~)C_PA56*q{m{L_L0Mf4DOS1^GQ6`M2`0kxZuFBiC^v5rd?sd>_r#rG=+gj_L@euHry%L|7#u)=mq?iLAE'
        b'OLOBT1Yh%L2|A+zoyl`v?7w9cOO4sci3X78rSz&r}f$Yam?AU*0Oo?75lKcmpbbzjObbk1oE#*Bco02QCh5X?EXOQ+&k0~xw'
        b'1r9{uwuvxiauY)5%M|Y{f(QTn9oYs?Tren2-52#Z=_42nqW?>-@yHnlsJM4|$BqFSaioCg-!jsk52G}*5}I5FylD1kA={4;q'
        b'ZcsXwwkIS7A=cz&?mLv-WL=rLPUtawmad5m?7-FevqIqDOOFi2m73QapW!oI5`#Xi4Tio1NRn>PUGM2X@TyF>*LG&Y;j<1pR'
        b'1N1TZMsNe)70G{jKYzItWOm7Jn{oF8{BRpHFf%%O<ll2M~R;e>mts#CD{Q`=`#7@DO}poIdH^RL!-HgU9PW&rJ})f#l%aOud'
        b';N4G=7G5AcE8@#`+8IA{60-TOESe5q*jmo)`iu&WV~n%X?01=-wFHnGiH8KGH1`f4^J#``aQf|rgQDPDU@3-BpZSXJejG}<)'
        b'y(N&~$kAf_$;hpbi1X|+$yXr@_7~Iky+N!jR-4HtBwk%V*>!XO<GS?vv0YP9eV_#KI@Z*DleYwS@FTVg3SeQ429e+Ro)e9*}'
        b'7z;l}NRVW+y!_;s9E=#GMDbWB(n8!-8Nq{xykj7AGO1ri?(h&$iQRTPHN79%P;sf93RT~&{th9gg81RhhA6f-CWG(DY#V9kF'
        b'@NEge15P2;%Q2+!<&90^lr5=$a24L4Go=FH_dPc6A<B`B_rOrBB*|+6E&WS#Y3aQ?v~(Ji!AH2nrnoy{xr2NgdiM~Vd$X^f`'
        b'^mN&d>GmL!`@ZzB-{TdtrVt0_l9&&jST##r38WT;n0_r(u5g6dpx}vXyDAdHG0JE<QBvOan+i@OD;45Qhh*o09q=874Tyq*K'
        b'^4$<7X*uN{1fs9rLKFz?n1N9~Kcu($nft13U|#<vaw*_+zW+zR6VN8S1FTZi>hubf_sV#>h8SD4#+h%57zDJeyDyZSC?LhUs'
        b'j;<GEB=g|uL{{<o+-ca#6lXMUPYpd<M9ltgmr5xV)t(f*1AqgSWVtR0??5^;#)_np5?zXHw63otz^r3Y}xoZ(n_na)o9(|94'
        b'pU)qdm3Zih!1nIn>;X3o8Nk`PIM5}<g8=b^-X?(!XIP=NuD#(}-5d&e92%y&Q_3<3ts?VM$K*RwxPR_&NpS#tK8o!RQ1B*^C'
        b'8pzskz0zelvXLbtw^>a38!OCl?2e_#EYD>x-=bl@cNh*z?5ymg9?2Z@xAdy6o;WmB5r={1k^X_84dmjbs_25!M10uDvgrQTa'
        b'1*co2g?+@JnYf*WM)IVQ9OeO-^+U28{KNUSPg3s)hu<T}v{Spj}4-@#P)Gx@BL4!HEAV{qY%n9RQ>8^fK>A44C+|(l@buriS'
        b'F|IV;vXq!6$iRef^A$^!#;-8H6rd9nfU>ALb~JzRLez}<3Q>*OdCvK*xx??S%?Di}xSx5{q?ASu@KO*r`qDJ)0SBu7q>8%RC'
        b'dZd{skjs~^c#arVo)z*xKj+Y|4t(JGHp=^iLUNH~SeZ;``E)F%m8z0CGqel3>E!%!z!6M7#==8&*q-*c%)-DK_djOBzhg~5T'
        b'>v8aLcl_iV%>)c0$<@lA_M3@(*hJ#NgF}8+Ft@!=?bpIVaxbVP{$9=<7$~_NQd>GV#sG)yRze4UUK}TnF503KUdV*xaWrwv4'
        b'NHKh(}UqDeqAm|yYbfUw?Pa&*xlhI=7NaG|NIG%zL;1i;f>-TblXdwJ%xHqNW(j~)SZrWK=p!ws`pbCAEIZqf3!bk7h?9(d8'
        b'Wif65buUugcs9c#<xyW!FPvFo<3670#ccMDWO)_83toDR;JxmWqMd@FV$SQ)R|2zR2GxrIM7CQM{!~Pd=sVF|TS`K%P=tS1A'
        b'JyM&F0})}>2gq3BL|wl)<D78N+9?X#^r{s|sp>7G(~8>FiP=I&*<eR+ovbXX=fWNdxT4+~b(Tgw|?klTDXQ1PmnyF$Q?#@6L'
        b'81Pq#>o@4n@p>Y6%X65dmySgRM5d-DAkK;nL-EgRz6pNeJ?R)#N<W5pdf{Aa8$wG%_#OXUoYy6aJ>81U!;O=Uj*vP1e+6-<X'
        b'zID#;!N9QrjodV1As)(i(!4x!_^~Q{{Ge5?jrysPZ%^I6zuA@i?Pgz4sjDLfaegtDmgvt9W`%9HpE10mM{3WG5Uq8-g8rLrn'
        b'Y144(MWm_HL6eIsAl&k1){HAWB`(?{!$V?fsnUH)7g)SkpoSC|0tY~;!p*1Zfu<;XS7hva9Zom>u0tQ5xJn8gt}Xa<WC^uc5'
        b'9a3CJV)zL<*cxs^K)Vs=8EC&Z*4#Ve$Nv(c^GYWmB*5uXpa`Z!ZbW7ad~B$1u_=-j8vlG9aqfc-q~!7{Jy?N&gj3xB(;xcwJ'
        b'sQcZ&di&Eb3Z$OVxP#HP`yh1TEHgzjh3TI}C4rPq;w>4!R1|AL}2@+oUM#qO{VVpH<&urSRyMWeBV&65Z=B<EIj;~s=ts+Pr'
        b'i<~aG2??3I0&i!rOM2>f7%7v)O!kvAudlD%jhV9r9$_YM(uME$f&<Wn16;G05NXaW9zRLec>SliML+U>C7bnn@A^-GlD!=~e'
        b'qxk8*Z7}E9w#hGZ21mYM-0a3SIkFJ<O5^Abm`~)5xIOQL1=gHrz0u1qbntrzyG@`;8J4WkpVm#32;4$Ncu7%7<xUwPm<({;$'
        b'uf_Y{MRVmq|ng19cxJ|5)ViwVmYkm%#A&~KDmM?jxQ!3|5m^N4NZtW%S8Ji1?if`iWvoI@4O=h?b1A^vLMoX4F@6HAAe<@N2'
        b'O7pq-V)=KbJ|oFiS==CCK}j2;^KZ&wAfs$x6PqT>)j8#Q{l@?mM=bd^T>R%+PyZBw3J+s&se^q$u^`KHc^x^62)=U(Ko*_@I'
        b'2XMVy)k3jw@3zh~|UQd5vVC((YxK-8M_nY?5hO?cpfIi6UZhLD5ov)I0`T7-2dvOox4b|b(iT@H1PLq@*jQ9p}Lr?6omPxp+'
        b'}gxm~*bh#98<vS6PoZzz5qnWg@dPw8z{s<0EID6}<iE_kt3<PAVT^=G-2*NU(=kvDb@v=}pc_?M=pe>%Pk#y<e6-5GhZkHaI'
        b'r%95hbne?N0Uzjn%NNY>>WvJF|De+q9+0#XM~RZWLPtyG5h*Si?7M*&#6~P-9CJ?&BAH*j>G3KP2Y;@FyP538!m!0pu6Ch34'
        b'-dt&b;{Xz77Tohe}8rh?zbjzIExp^Ff@jPJ$1~33hIXhxUe_=)R{BZ!pLyU;S;63+;D2-yp-IwfJT(<E&bi#q<aUkK$E}R*='
        b'*2@K=-Y7n+INH2ol_x7ZXz54kld>-P!}cQd%YS1?-)}!La*s`29CMB&wWb`=ciN0uf9+R6(@K`WRdfEo0PYL)f8UDc>yXdm9'
        b'bhYA?>o+?tFf-_H7}w33@F1PYoJ&_Lu7O^3<-dsx9hm&y?<6(WzE(6%joc!Y(dP4f)@gHlFvxckt5U?>7ZjwW~`ErK3WyH~u'
        b'YcE1V|BCJp|&&Ns*Ru`{_bKj=~E3Ef7AuJS&B;kgBO$9^o(RQwcnjSt75&jm(nOZ@Qc-@%mc(w00n*I`F67&9X2o7pzjjq4G'
        b'MaoMDMp5IM?kBux+@Q;7buM!%7G7+{_#TV-fQ6)SCs$0jtp*euZaLolY&QeC_G*ReK6kVaEjWo>F=|du#KNs_Cut;2zfn`-u'
        b'zm5E3R%cA>B$O*!d$)bIJx^8U_|G3K-?*_8<osS^40lT*@OXGx|*6h)`xJ&0F&3m^nrJfgWr{FrO9=Oe7n{30d-wOu%)J@xr'
        b'~9lGe}AAaTGvp7U`&ZekD%epwVON<&KF?FNliU!zGzvg@q&c%cN+9)DW2DUduaoU)`4yKyUjy%W@*ydxs9q2OI<@j^*2za(w'
        b'^}*$A+N#Cxew0`a9!)g<~-Umknw^n@BC0YaGX-^rXh=nOPt<qS`Er5jO@O74WsVPNRDG8;2>_7XUToo?clbF+fiM~9k+4$I='
        b'f*DSTUWz>xlk{i@_tWHwH#D_D(0h`u_$esBJ#)>|Naj5oCs!qXP5mf@zxEV^E>wiOl9k+w_Pakh%1EDWxw~p|3D#6~|MsKqo'
        b'H7vXd(R$Vy*<u4v3}*JVeW}JFB5Gl8Lo;uJ_R!o+G@5t^hKN%YrDvpB;hW<QYPl*}9O_cE+H+F2PXL3u@XNmc<3}mg+36oDa'
        b'Trj}G~~L|GeeEQA@f3kvl`@nO_>x&A_;FOj)e9FUF8>iUphe#77EYejYIa}(NjT+s!T6#He-+rOO7{Q_l?7(jPcJ%>KIjMxb'
        b'?PCGERvXDV7asaf-8sTJ)Lr<P#wrIOlHr7AcWZ3zczEhF8@dV$kd+G;mK_^#nCEp02!of@cK}Qp7YR?bZ@T$VgyRt8c%nM%I'
        b'Xt>_-UCmc9O6Cu&jon)Y{85-W@t(3|Ga>(!&f!Q!55qV;x9NwkV3NojoWRy7tLn|!?DTQP`(lBF%PHaBMxush28fZoSIj*R$'
        b'7v|q>x966~2%*;v5x-yPx3kU5^Irxgd{9|{P_8w5>wA)tx-G&p+{ZDJ7bN|z{sXQzn>8P@2gtzZrn9W!$@R84`RgARxaf0Jk'
        b'r?02@3JK7dsc&#R*+LIV5GI<3A7+6Wd5@=_<HDw3F=j74T{FZDlDS6;61Karpfr(uvwo*fyr;BL>itqyMQO|w=QDSa31+sbT'
        b'8sE5vjQTi`^a{w2@l>ACd$fqLjqYJN~<MAuUDzYWHUFUjb;eyKio}eFU8odW5W!#=C5%Whd3;R`i!Ng77py9%+IBQ5R3{xaw'
        b'7JcUcQe(_6(fWIQm%(q-#oZ1x-kaet}e^XXv9M@VB7-S>yeihK%>9D=|lcd^W8l-!@2GfP56KMD47tF`z#i>0>fNs|KloBt2'
        b'eOp4CP;=*wqLq?S^K-}TE9q=VwCdCc0Y-gtz$l<7p<wQvxuYbZx~q5<L-(U<Dw<@|s>d_dB3ivR<XLlqWRC>jgoyDgX9x{%('
        b'@N1v|pU_g||_1Vv3`>voDl;*B0&hs+h5w{5o7XIgK=r7{I>7u$-4h%>>t}eV{`;ZIXIOgvPQ5r#zRO5!FwVT9sZBVO@g(F<I'
        b'gi>%|cUABCh}3(``pn>F|NRk}I&%#8%iK^Ys?)|%W*F+$#ftf>(uSE4?K_qt<*)fe-vw3Qs3sLj3LCg_L3<CGY6RujAGwMp_'
        b'XChKTu}_f{7v#`-1vzYOFAsV`m^WG4&E6s5q#`6F6~W9Acn2lo<_;2QkY7^!ywf^oJG0iSu~{=r7)7-c8DxIlI5K@2T|tE+M'
        b'd;Wc;tG)lJ4&5Ake>SkXXbbfg%GecWzxf&O^ByOcZDT;0O~o(GtjN$OY0%QIgN99ckn=K)Lw)(k?nU#BlY&)m<cZW14;J*EY'
        b'U+EbNU6uqyfhqLhi*?a0|gJ~epf`Pq?J-2dQ^|7{bnxdp1-gu$NIJBhG=*riIazNiUi_p!z<i)67Ng?3YNb*F_O>HW?WiQYa'
        b'{Bx-f~G=J49CHLz$H76x_YuiT<UW2R|xPD<W`u?gujzVYV6r!hb6h1W9c-(|6@J~PB^aqU_QtXv`JUPH`#^wYydJDe+Y0#Nr'
        b'r^}l_1>lNVXm5F{%L*kQFPhp1jbbQ3LSny#C<&@W=c{8FWYp-55ZcXxx<uZ7?X&3O%?`~c=EJs&)k-0fIpI?uw|;<hNy3kQ?'
        b'IjE%NP}Zute_{uSkmF%t{^;fQr4>KVc^CPmT$oQ0t+Mgnx@E!w{PLF$We^n+d|O|*)3^4^{$65MUW>}a%ycW6$a7$xLL-g(G'
        b's%HA27cB{S&1rfyAMl*D(ShH=TL%)6IHDa^hv6A4E+}7H;aZtVscXLyJBCn1KW(1yg)C)XxQ6GBU58<}{Og`6k^Fe?E^uamO'
        b'}3{O~?Sv~RZ1U+vZK2TBvlY6bf@^kkux=bj!05tSQ+-Px2z!xBGLF989#Zt}ELX!e+_54K8B%a^e@tbkw>P6k%>sKGBuWB2}'
        b'jx(~=h(&?V6u~TmM9lvf$N0CtGseXD=nmA2eX3Y#q(Mfq+*AnP}Wpi|~e8zPKsHh$MrDaq=4gN;F6<gEo31px(4G%vQF%x6@'
        b'SpQ?341<(%(+Oby!jS%b%RoPaLc=e!q51pg(Z6&E+|L~47(XMxOi3soR<i4nSpye=^lWS(M1}PxUb?~=>QL~q)n_WGlLpRDz'
        b'I%G>W&jQp!|UlIJoIN#K8rdls(|fw1Te8!j7`|IN}(@IXI;$e;N4sTRf?F-UNQk`VBh*Kf+P%z#ohN4Al-l3WpKx$KUt%Nqf'
        b'farQPQQP+Thh(3?z2f)V}sr<bx=_v~FXWOh%aKkOCPVMl3S(N`J|xogSe%E>qWidk`U*B@6SVHNbqKyOle}2!|}oPP9xBR>*'
        b'&-LNW;zMznvHRmX~kf`7OG=IXuN5Crf2buK5L7IiJkEA9HAWrPDG<@<#0OVU6lGt;l;T(E$MSK>~6Gu#RKsPxN|4qvDt%{`X'
        b')hRS0MDKOhK%sDw6At!!uEW17CNla{jcuz>79s@EQ2~=)#9tf!89p_y~@jqc($d7&*>i#Q0#pFE1Hg%PjLWTb18)tO{eT`d7'
        b'b|A!;%MS9A8b}<m#AfWe8c-eBr2gIS3@s=vei$`o@S;b{N*+IC>X{~Gz#Oxdx5kPuy@qsu{BWe$kP^t{AAZZSEd>Ky+rs$Y5'
        b'*NflBR7%OqPPdQPR_vO6gJyMX;K-C`-NRTMy~+5>42n1zz+b|uN^O$+c98t`s>4_h?H=!Dk~K>V4}w(PR1+G4P!V!cOI+m#C'
        b'~))ybSbf@bb^2gL4U<<;zbNlOUmKM)$GhD_$}~;3Rtw*b(3JXXUkF;nL*i+0$p`QMC3)3zC}1G>RqDsm%vg2YX0c1^;;??M`'
        b'`W@EmIv+^(p?4|y1qaSmb}p2A+p-h&XgvVJT6=ucrU>X9ep@vz;0XUeWBJRZ~?92zzm)DR$>Ir?&xuAL}k^IVHI<1GIO`o<r'
        b'gc)i;u4g;Tp<u)D8Mqv1Q#bTEPRu}>Yf|!oSW>7=i@(-=;XPS<nqpvMJIL*BVF;J+3xzzd57=xN$G$HV+TX<pM{fVy$&sR(_'
        b'WQ{iCO+V^TXb{)qJzL<SsPUnvswa<;b#sjgL^=?1g8&K-BA@Kn+Tlpr#3%>)Z;uPglZBV#%g6Z1*M1n5YMy6ANwh+X=J{O(Y'
        b'A_YNi`zoV20-E2*H>b}tCh%1H_zY_6{SbOkF$5L`Le?cBW?*z@hCQM{%v^SsnSEf|3><e+H7x#!i2=9C+uv`=>dY7Q<a!D;e'
        b'bPX@av3*Cog6AB#-Z?G+7r8#?9YVkb+WwL8;f`{|hPkSnCo3`J6?=H^1dRLX`LlZhuZY^k1|45k1Z*A`GLinleTmc_`ET-Y;'
        b'g#M!t4D1NPTY8ea0g4C}wjj*e~m-Qt_!5Q#v?fY;}mq+&<(1aYvC`S*SKKO90sh|7xuNiNB?!ioo>YmM|>`c-&Q48nJ{l)5{'
        b'g3DVtn(@HBD>7Y?A9Uh6|mA*LgpqNc}El%P<att%T^DrY|9f@)=$g*)63pq1KAGsG#Y6Iu~o;*i?b0+dAX^uLgJPkUR$6q9C'
        b'5fM&J8LxS;Z<qk(UzHz=e2m$;4hF8xfln@MzCmt3Nk4NwmE=Res(Wch%3SxYV?p;9rw0FRb<{|D=1GmamxxgDZRJ%(ogns~T'
        b'0x4{u{m0GH3}izHoo+o1|*ND$}xXU7bB0_-k;t&fkhk#Dm%{B_@TD5+AlNxZ{!hR7po1`rezCC-+@0(jLvOnhoo}mNYPycmU'
        b'p8UWA>bvhh$}uXG~(6e~Ly#c7hx!6LBlnvwg^i><E7AT`fx@<z*{cX_xF+!FbCp?8paM6#Ocj9$yoZqNM=pn06e%|E<q}^sC'
        b'6P$u@H{NDnQIEw-x~lKwx&-aMYF@B1Hj?!E3=$2?`o5XzV_kttKiOp;_SLuiuBR4R!wB^eq_l_Vq;GKG*-hRT=<38_@3$n?A'
        b'J>-BQ)>+|w`KYst6M;%XV@AcekKiAsJKI6Ln<5!){A(yA5lF>esam60kFm9FmZF4aBhABnA4C`<dVtr+#bGNALEdw^ZmHi-#'
        b'7DWE3I(7LTR+o7sP*6{74*B=MmTzYw|NNb-okHXrsuV@mrFxR@aLV=({G~yzViEqR$ih!0CaV)dW%lHP5#LebK?GEZGMx-cz'
        b'JC?mZ@lsEk%m}?UIUpFRsb6%F0GSJeyph6g2EF1)$-+%AEjqfw5Aa_oQ#iZnt4l0uJY(N_DV8<OvlOh$CA`F(GSVB_cng-2A'
        b'SBQk&#4aMaanAvj2ds_c3yLT+i>E7+EOYcq1r=sU!v5#dB&JAXGrMJe6+>(st5<rww1E-kI+VWT_T1U^hhz;pzPOG_p@{7%t'
        b'zDzB0JD6<IcF$I14{-G4#+6~q@C&mLB&`iz4zk5|pZ$U_O3=f2HW<o6vx4~ic8d|B@_wjpU(n`#D=B92lrB0V_hEDDBEWD@y'
        b'_KR;Ms5*$4aOx^b*qRZ8l#pf?f7|CKpFN_pzu?!&&@uKyogAp{mDXHTDgCdqu5cy+VLY!oj+6&S1NqR;LIAC+X(<T{{ia~dC'
        b'zx7bj9xj;Q_p#!eUl2Pg{5~@KjD#cTXz*w1b`&5aeoE8e-p~Os4@=%Ef1`@2dWpov2si)0QJKVjyWKuq+K_qKBys-+DI8eK9'
        b'9XF1Ss>qOAlAK!eJcP{-f{IC9lHoHn=Ui+OgC7BN(9y!ydOpRW4NI=Ht7pXu)YvhQk=YSv+YO#0>%3Yzo(h+5SJe|YzTX)09'
        b'se3*bL^o1E9KSgw9ds5DpYQ#Ji)slX0;5a7(kfb07l#pDNz(pnooby^_AK6%g*5MWm>uLHS1!lP{c&aKQcbj_vsXgdV+?l6d'
        b'a=IVPZ~PXe)A6$FNkg>GR|x5Y#0`9HI0>@7u*>lYR;G@ZheOYVV-vJ9YXx=p=jYl0aJ2xrJ1{Kbi(zNgyiqjuJ!k}(VkPQ1I'
        b'|+u$|x0O6uT@KDzB66b~{K1eL{-CDN9q7Oq}>nzy~Z}E^TM{>7mHNko6oSClL4en*><+)9OdkeX)UPpI)4QPJy?t2#fmKLfv'
        b'&R#8jK7c}0tH0XU@V6*zc&j#i`Q<FfGEOx);V1n#kMDu)Rb=JnDXty_EDAmnbx-;wN$O5nso3;BA7Dm%)dR+GjO6Psi)vhSD'
        b'3zn-Cl0ChQ9nG)Ptxq?F*hYZ*aaPbK|c{Zj5so|wDX<d1w{2y8I9p?m1Tekxv|M<OorL+P}a+Ok`tJcEroVJ?jr)-=)CmK6K'
        b'QJDwfVkrYC^v(%C*aP?}0<pp!w!Vbj=eUeX7C{i}oD7cI|Hj-XyXpo=LopV0>3I1b$7>cp;DyxVLOkKna0~tRbyRhbwErA^I'
        b'JXfA=^6HSi1I+)g+R_ZQ7V?RkEPfK|5GCZWB15Oh)0tFrQQ-tw=Ix)ia=6%RPkU+tP(NqnpM_13aPd`bbv{&3pzSz|cxQ>qB'
        b'_T}Kj&B*BBPmd%s{eq&mrV@F33Xt@&bMydK7enl{0qQZxa>SLb9B4nXsV!j-9xyu;S#XTzNs1#Fk*XZ<RF?s}R%<@ejgj63U'
        b'ZAufKVJr^5>dROyWD+euEFa*&=sdSP<4YG|bUbRp{O~nNXu#HW4$pCNLiN{cmP6_aYcYliy_AS&Ik|X9R(!O@D==pYR29~ks'
        b'~V(nE#st<X*8m#Vd(y`{n%f&B@&cbVfyy_Hio-Wc+5jN_YEhlTP%WFJeB(tn<Wg1XHP%W(@u3+{(1A|3MAB?KIGK2S(yO6)3'
        b'kOt<zNwrwb{XO`>uxyS#9jPMGEflV9%yvtGq4%$xEFqvd=G<qn+bOo?Lb*dUGkzs`x}XaCOkhmGhDkv|g$4OJZa9$fAQLjkX'
        b'g&xtCMSD6)dMjK@oNylsMj+I&$TI0Czu>pefo_k}=Y_0Hg{=bu3-lheME#a0}8qTeKm(_8?wj!zC`SL704g9m13xOEYS&V(2'
        b'3Kbrm(266jl_wPYjpe&@rr)r-F5ols_hvT=stwxI+V<bIB3ClK^3kt90T7FpC^=6oeL1ct}$jytJ$=1vX-B{lGyo-2^?g#@8'
        b't=5-!_O3YwA31)T#yG@ohH7^-YM<@{*5y0Nk36|+wTzRV`EfH@sO0Y0KE4iz`TJRRedH`_#4Q(#PVW+JSp)lyUvW)Q`t+B)U'
        b'@llzZp%*rA5|Hdum-WH{3{D;JqY~X-o>l7<wyb*7)f$SZoVjb8i5_jPK?)=`h;P2M1>}qCYX^5Y$R4EZSWvQT0E&+aft~Ex4'
        b'6M7IP6bIAPo*^HYu&!zEO&ntX?ijsMXPvi#@6B)1PS}XGqe{`Q3h53KmqXohsPza0ec?l%1Av$auv9X*+&%eXJ0wq?iSY6DR'
        b'HzdtVU8V4hVvA}Y=fhkZMyseb9&9}PUDiQL!8SNOpMlD#eRYjRnY;m<}z_4@iEJRIThOE56oF7=mA;4`Qow+r}1+#hLTC4XK'
        b'7i_q#>e)v7KpN9Z_7AApoUdIq%>HhOIfqgdvm|1*1hCg6UKx=z;)_o{`KrYw>Dm*?;#yPfkI3D?T0cpl|qZi6BEj^LgaU9Z)'
        b'i3&~)t>poY4a}Vf{DLq@u05D9hRpv}H~MpvBofF^`#PNO5ixGJLnR)X8t)P4%jM<vdg{RhraN98Y2|#N3I{{^-&~nvTSL|>&'
        b'pEk<@KAMNcWOkO8v$ZH72F6nDuApPS|JW2i-UX{<-#O-;Qm!-b6waMM@n*(6Sb9OQ<n=S&HJ-5%CREG``+%yejLIrgXV9uzg'
        b'>fXme`A^nulY5m5I`a2CDHZ$7ZPi<ke33l5LRJwC%S-<MUFOh_Xuh6|N@;qs?PYZvz(CsDMU(V{Nx-Z!nR8*u*X8aHzUeMR&'
        b'SD1pEo%{Pd9LyBz#^G^aA0pNjq^g06Oqs-q`F{a%{13s3<q*LRGz61A2ea@Bp#ZeKR&dcB^P)AGZv52A(~Fq1XBJ$7x&G4RK'
        b'IZ$D|VpIp^>_?16r`S4sy%E9L&FUowJMK{^>5V^V|ci}QE9;_tQU-lbbSpIrQbh~+JI~~-smhTp_2pmG?Lc{CU>`?{#tNZsX'
        b'DJqgbFhVGA4df*&3~9@+<9LAbEqfVLJ#cWd=5r@cnI<iSM(}%AjXJAPNsZjVXy40G#|<Dw?L$^=rT`--jXpeoMf(asgsp7Zu'
        b'=|OvWJp7o=5+Sua*W}+rAy1Dq;C$=O&mljq=tqU^%vFLNVy{4nlX(dfdb1mUAtx1;R-CrAD0H2^P#{%eCOKa>xp7zhaD4|>v'
        b'T&HG-)E-<FpPfgh^iEGF*_^2OqnOwWS~Jpa-SWrXTOGU)_ctel)#1z|erASajQ>PUNtDU9)@%x1F>6FCqh^>=JUVR*4A!3$9'
        b'`D!Wj;Bh%H_CdE56PBRE$we@jdB!ehIC*QRS2_n${l)x@sOX{~o?irIdJ;ZA#)ewF_A+JQM<bYSlRRI=0)3J%<uasENXffCm'
        b'R&Z7ja05mS|ruOsF4}g5GG|n2ZAb?d9-H+<8sjtA%;@wt`r);8dB6>`SAby4q_AOZNOz196CM%XWqhfgoJ+A+Cl!-JbgS={g'
        b'`#t(ZxOuls!LREXvOFp|a&GP~89P~UcAORx8#?ElcNeT(RxF0k%FnIAaz1QD`Hvj3M1cE~s2IL*$cS9LNyJC}M$p*oopX~C7'
        b'hw9F%+Apb!F@p5;c1?nj*}(7Gk(w{13_u@xD(QL;4oKq)!hkYa+eSYw=~K;*_D8RMZ&@2nwzf1<hS2NjFLhf3)i(;;p04btT'
        b'oNiyM1@%M|zMVrdHmqdrd$?c6%0RmvVxK=aRLS>>(Cl={HfoQT~zzOx}JeY<r!}3!+@AdrhA$e;`R(cVJ#h<q$L;jaB+(e!v'
        b'8~C|#%RS7%9sKv?1BaH#`DQ_C;8KagQ=LN#u?+Mf&y23%uMHm^d%@@F~gO#SvN3!zmRI`VoakAkbi8k!@#`6$$gz78L^4G~4'
        b'T^?zjECtLuV&V@I!J!cX4c2B)Lu~b|N1c!>`mKHLZA!ozw$)Q(CSHZ?m_r~X}AX;elFiEIT-;0MYLGi$_$vk}di^}BRgvCp{'
        b'GW)$28$lpjAp3gR%QuWL@W5E$!2_=4E;-l8ob}BZ9%J~BzV*B@jwI~+j_p+DoF^$|wU6N+K5e-`4`mmn8=1H(5Xk5#@_ns1K'
        b'me0-nh#a2NO_yaq1StOQ`YiOkkHX#<3i7&<;w<KojCu{??Ry<Xk;C>o_qOEjQ@TKymh+1OtimSo=?{jdaVdKNQysk)@+=#w7'
        b'muDcZFRFz{A7x=d`1rs?{k-C_(;ZSaU2M41PZ8Wbmawjfr-0cB+iIwc=rNzxOsCFBfLWD^<H*w^1Dj(S+FwzlM<Iwnx_|*d+'
        b'T$uqpfTGQx3*A3HNz$|>Jd`VtTOFZ-pPl+R#CKLlKxexCFS^%#43(RU#QWE{l~<d3o=@WD*iZQ@Ha3e)Pw1G~RPk~wgmzk9='
        b'3pviuhp(AC2C(5)Ox^=$-xPPeo(G`jXL8@M}$@hcxjPR)V{hQwN9}oy0wedJFn6eRu(p>g1E9i2O9z0B4H+(N84euWURmo4g'
        b'INo`HqSmDKuEU&<onJHPlp`pZi$F#9K+P`WlQ@X`L}#p0yf$QoWN@WQ@V)4sCmkUEj8{PD!D|Q9<D4gUe8Lo}l&))xW}IdOi'
        b'x`Owi2q>*(ADc%!{c)ufh1Rc?T{ny3GgRJRo2Khje{~O>;8`7J1ND;3Ryuv_T<Lz(QkYx-kQ-kM%#U=*a>oHU$&htB2Xro%J'
        b'2Ed_hp5BR5C^dT9oJHue`+)92SP+Kc19Fpe{H;?{ly7FEHwsYMOe_M2}h>W2m^`x(%$7+1fpB7a{QWjF{bBTW^+S)^zcn9P6'
        b'g1@P~@j(Uv7TpKBf%gQK+loh|;PC6JIe@a8iYzGF3$Se)IALe-dcVE3uI%^Ft(2yocX@QdTy@A|MQa);XcO*DXU-xTw3?){v'
        b'Kf{dGw!efI94(RpLIh{Y8g-{`dU&!Dwd(*}XZ|siy{rK%eQvPQYU^4VR8?ZDpdc=DgZNa>V?@2k9Wd|Nw9<{>!Z+ixc*Xl-c'
        b'*q+Cgk+wNJ?SQFCz6^TUGct&Khdio*Y`)*Z!3<sRZhRsvz1;`}1hE7)%X(HITzF7uHSQ|_<A0tGxVbZ?fDSX)(<y`9QrLLet'
        b'-*kYJaPz_ShaMxz57AhBNw+joW66F4PMu(aQh^G$D=*TVd6DR_kl%n`a|RC(CyGu7NN1`<^5&v>AwDzqO&|_b<*rM#&W<Fgi'
        b'Ab=thl_6b%(5fYLfEwLYAa^Y15@a;ANfp{nyK@q!7AL-=leOQUp9q?-7nhtjB|YTtHmdHeXJ#Vwfxywl~H@WOBcSoqiAsWkl'
        b'`Q_g}T(z&-5B{;>*QHZW*uthD*)hmo0f>I6;;%MkVyBKT;Y#zBL#^SY2n2LQs>#9QzjJoW?%l3s+-rIDl7KNb}~t(`?~2FRm'
        b'?R+}~M=k&11wu>hB=T5c|z<#iyYw1#i+RD&~BUT$cc!bdAQ8TF+a|_f`E&ud;Ed_8qu+KUok!!iRzfOA1?XKepjAa#gEQmyM'
        b'f#hTzpYH7R^2J@QasEiqDF$d}RJ?1vw_&+i-8F|RWUdBfG?^-Xr+|R18;|#sHj)PldM~=uZ6gW6i+{fY!ru1R9u){rz)0AWb'
        b'j}nUK$U*ro!)d2ehSPBi?*U;=|Ri?;1q1K_6GQ?-Ong;3EKwy1QVPe73}kYdFMYqE&cBlfMMcPgwj(ffn~dLh%}c}5tQZ0qP'
        b'l!CD;y3P)c)e=0@yt3OuSoieFzb(QNg#bKK0^Zs#L{>>AD^fa<&z9g;?7PK$_XTy~-YpH54Ei8dX}`uv>@=&K`8+Xrk}LLn6'
        b'mpkIIkP%MHY?jUA^Ph2eHoZ~D-Om&O=d!95!L+0iB3$~0qDRUc8QrwD05G_!W6%YMq+4$(>r*N!F%E&t_#Zq~7ztgKXX-AFv'
        b'IAH8$N8>$3Dr?-8Y;R2Sa1ink}!!htclCI7UU$%f3Zfm}?mfl3bH^6$|&B*6C$l!UHGkvn24@@R5m?ZWb!mm&WEaP(T%=|E='
        b'#nMVncjzshjzQ20Nq5sKc~TOEva8WIm7hS+pOUKMnh#mPM?rFv!6f$+w8B8NBs1j`1*RkTa}<m52_E<p(-YYEZ~>z%jf?-h6'
        b'SnmG>BNEt9!**2@TV@2KsBrtMlVMyWt*NK2!%sblO2ZczP_VFkpbvbnw&i6Zz2@;uS|A8YUQ@!Lq!N`aPjxJvZNt!ewn+Ghg'
        b'{;O!dYQa;qwp1%3Vi6%NW^se9LPBXxX{Nrc0_L6f#z5T^t&q(Z^8VthFcW&-$T8pC4@Fv7AP8qG`^S9XbSsYvn{v`-RZL(Ab'
        b'v{sY2#7iY@1~v}Sc*9h8PD`z{)dZMAq1U(2*BChruonlXJ6V%`~%{Hu&<#TXY()q8Y~wjrxTpiNP-A&lJ<M5^_E_^H10?IUy'
        b'NR+(tHJ>#`SPbS}&f>at4(RFG+{~B0Ke($cf)FA?!U#A%B7Z2#I5D_JY?%HSXFG_*QVUOlNOepe$Z&xnlF?2svT`>sbecF7x'
        b'`W+V|iGKL^$r;XP2`f18Q_)I@IH%=H0ctW7vt)SYAd5CU2mL?WE&u^-n}5o)ofedbEsq2SyR$&oI*Xvi{tXNi7@up5Zl+Eds'
        b'uUQhH`xMfeR~yGrH?i12CpC&Gfy-Uwrn<k!w1DCjLJr5i)q2=;>RM79VFp^oAvpYSv^Dxe~Kbs=+_FE0@1>nMJYp@1u~{MG|'
        b'jKo%R$4|Z<djx<p@MQ$uOwb;PCse$1p4QL2GV>Z#f7m)w6?1Qe9+KgZ^<ntn=tzjO5$7g@Pn1|7@$U$Xf=i(MsxY0KXO~VlH'
        b'~hFq&xTB9M@v{{3dvMiFpSDSxhWbt?+?zTNvj&HE!D8zW=nUTk=m0@S;;$eDTmBLYRX1+fJ!$^?=w_?sZuha0|GJ`?3~crau'
        b'87I=G-cPlE$$B?8!7fHpUmDv_%Jb1SMM<Iq)(RkOie19)SQhS_*`fKPJ*x~RN#t)GnT<{b=5-!rs|FXbnsgP>zn1-&MKa5cE'
        b'(c8IsYmOSL5!kG+<B*m^5v*2QX1j57njh)^Jh!#qJ33m6PHa1GQdxG4f`m?rxyoAeJzS00TBB7Ebx#uy?%FT2>=esz6q9lk2'
        b'U9nzlpg?MXJVqCvkCzn(X}{`%d!;=?w)kyQl`aG1+<aTN}+2l{1E=z=<*xG-=xItW?T^0lZ^=EHAkHmzeRFiM1*%j6LA{(Un'
        b'|yP5xKZQBh>DH`(H`_@x<G$)$1?=2VvgEx!Eo}yx!T8rxIq&14VRG&kPr=jnTj)>7;e7BH*nrfAf685`wB<Oy<*w*aXULO6n'
        b'n(h4>-Qhx6*6wf^iVUC9<cyy_8(J$1r|3yw!UAwZJSHk)v1c}`&Rso|7DY53sVdWSgLwwD;joioyQ=Yz)r4pO*Pixc~v?g5*'
        b'r>nhAg17u+A%DWr0w;&bGzNGhty-FKKo}ExivCJZ%W`!CZpOZ5o?~9f3Qa-B(e2cwd&|9x1iWYYcj#UZ8qpywP1~=Y5NcO`k'
        b'KE8SojGAnE?mo5_+Z<M8R^YV9o|J5jA9(6>o`(*q-u((|i76sN3d8Ap-h9DRKuFw@<rr3jhd$P%d~2gJPNGFiuzr}~G9KbU7'
        b'}sBBXp(;XtRC7tDZ1dfivUJNyREqglu-EKHs8=Gl|d%)(C3PXS*YlV?$6oRPi4(Z6NOmu8^tIL+<TiEG0ltz;ip@)Tl;wFA>'
        b'-wp?nmHCX7!Hs(|snOb;>NyXttOgGL9E$%L(TYK~!;w{*C`BK9HN4;q87(64GWaK88J<#|da!)Acr2`-x?TcU`@Hmn4>#^FD'
        b'(E$Jt3!JQ8lxf4T>#G_sb=@nX#oZ}Q&2ee2$7M_Ld#M#MEoZES#C<qP^|l1B7^i&Xt+?8w9f%G(3nEAzFLz?XegkH+*D6BW`'
        b'fcEEk@Xva|@^{j16{pk~f2j4|m+O&301Z;w0dGo*D?}DNIZ$CIJiLS*ea^9|2{yFv?fiAYAUls><;o#mSJd4F8H!38Ic;v_h'
        b'A64Zx92f|#>A6J^z*7ydOV_n>@G{S41e+<)9{FAUFq1k980kLKGJ50z0w=DQ9{Y^w>4KzT)}Ea*GI%Ic(U8j+HW2`tulIQ_-'
        b'bz9#b3Q4OYG3?ult9V3R($t*f!%1>@&-S6i^(%R(0)h<5h5@4i%jIB0BOji3*ya-{`~Sn;?wjjhEuOhR!^!gwt-T0=h1vktF'
        b'06q*XL*6oIQGs7OXB8a-8bRV1(Z9PYseb8|f3dIgfZGUIl`l5*I6OgWw92u(XWs3!m*{PazPA-c%Ov<_1zSF5|n7`zH>yf1w'
        b'aHYOVqXL7BPJ0`#QG_83SP@b1hf{fp<4iWfZ<BeUFR)9G0m2#^@DBmT!CVnrb~i=*Az!JXVBZOA<%r)vC-5&j%KG1ZfGO`VE'
        b'KENhBS&C78ef|Rg~z~`4(@E~)>NP3+u5s&FK$qelK9XvpaYx@x<=6XkR;#qPh=;U#jiB$7HdcVL6K4jHobT~-jz*+oi?8p%T'
        b'1T+{o_zWxjriHO=1?LC*nDA8IUlwRVvIoWy@M;<9MtD#u$T%35xZ!h_I*i;5S>g#1VFUxtiLC4v^_QT(sc5^O&ZD)YT-`FS='
        b'mh43>JPFXKFuu&9drSQ{h~>M+jXy#I?^X52dXZgCd3nG{o%xRS-Xp|$_(IbarVV+%S1eCW9BsV=eRp0-STIa4OZYptpz#=X5'
        b'9>sZJYL~OE}m9V(*@_R?z?erA-88es*QRWYSqrmZwDm0uA+pp~H+P`JwFWUWFwyI~>LDstV4E=C|wdkTMw4%)&k>0ik@UDYO'
        b'I15|Fd$X1n?E52heFwl(98yFH4UaNJ=bMO%n0!P|u_xpTwM&2}g39x~H{`vqMf-e5*RMq^6+OiTq4<iu2+q6L1@Lzvixhbs9'
        b'^Bwp`m*f`k{BMb)i*V((T$E&VF=l?`Bn7oz5wBIAw0bVQEinf<O;Dp?Zo9-vm)CyqpS1o6Dd@0<w{CyB1kAMnw^uIt@Pssg)'
        b'auUwA$cp2s7OQ{TfgLsHPdq|kAj@E$f6EC39KWBCsrOF9phr`_E_L7-7sd4`_u6Umc)v*sg+7R?ScGPM+e$@7($mQjX0vWA?'
        b'5oM9*5{i^4*qzhEjdCq?=YlnGZxqxl)e?*e>8mT86hnkHbcI#dm}psz&A2$UT|Oz4>Q+pE=I}NGXhh%d7Qrddq0rz`aBsQIL'
        b'Hng6h^<Vb$mp>Dj8R7I{Zz!-hK8A9_si%mwc+Ihy(GrBkB5jcGA#0o2suZ5~fHlk&tHq_MJ%<&HZh<4(K9J_te_)ia~rs^2E'
        b'Sn9|0KW=uf!I7A;MQLsD+<at~XO^7!Hg=X#yi7FyIKrt(FK;U-|X_tPb|E1MB(p0d!~a#y4V2m9D_ZY<39BiQ6phl|Q!QYV5'
        b'XM(Ho*d_7MRj(woD0XJKVqfp?QZ`Xps(Sxl2r2sba<0#vy!Rw?<`RR}nOCKvIkz&$HFnWFQec6Lkd)g4R+THlbQ`XBAAQR14'
        b'v4F*EDCoW&Ze~rxvq9*d-$9>`wIX2hQB14h&^~3-B0OAw>(SR?2sAIf<+e^nY86h(#nGMI7(;`n%yr&Q*?1=d8b+{6V$MzvP'
        b'hg_BpAz$}idpTiclN`oZu?f6jrs>N|Duo*Qu@E0M5VvbqcmBK>nqy_A$(5p+Re|Kzo6pQ<<pB7`KdNFkB~3jb0*0QKr}qbD9'
        b'Xd2hz0r$^O=g?{f%3VlN6)MZR!*m<I+eQ(M_qxwMv7GU>*0QlwDcrAXK;H(P+f%^npP`PS(cKy?oT6c5Y~|y?#6bx!BqJoM#'
        b'Dm)K0JA3Qb=<l}($bc0b=8JiMIU>b_Q4zZ6T>rqa6Q%@_n6sqm0cltmzPy<>4}@gve)YN|XV<V7Q(o|$_2qw*;QiUKX5!66R'
        b'jF1qmW%{PNvee^_FG&C%TpOfAMu|Ixx{Jz{mfKVP<#Q3_0J()<yBKPv3DO_g^pL0%AGHMz*{jYqESIAei{l_4h`@Taijk`I~'
        b'*D*h{OHBtLoFVl4Y(xeQ0*}_19BQ{>0pX;J{mQ-cC^X_e!OhK{gODKN?#s}lC`^IbIJ*|fy8Y3g%tz5gu6c?*xPtM4pU=BNS'
        b'Tlei#}*?FgSK)pyc%_Ds06XMisDx%_whbjEKJ$hV2@@qhM<W7oeJtqufWSzOW~#4v7=-!I3*O1<Ce8`WNUcJM{JQpO55dUF8'
        b'Nat|6pa{hQIuIC)h%!Dfu-h{I<PQMOkd^icDV(i-W!Di}txQ->3=?;5Be8W#?Nadq^pC+FNw1dM#FUre<E>zOV_X@~Z@f7pS'
        b'$KI{M|^j@Q{2g<$gP&yI61xba|RG3t^K5rM$Z^J^AU_v<iIOd|bS<}Yi<!&YF>*P!24wmu0`If8HSd{bnCi+@igma><oVQdR'
        b'~HUTQ+6Q@;a%tT3Igz<vcVJQT?_OdxqXv49U>4x}g64CERQ-diqDr~!@b(32t00cKy1u|x_(P0FIk|9}<14mGJW*f6_*Zeeb'
        b'xj>}rwDkrj3hqjD6Ow+IMM6tM^}9F^N=AgvnqJWqtp-r$h}Iz(6;rXuF{|}VYiS2calhryuk4|^&zF~a9kNsXkspF_Y>lm_t'
        b'9NWb&}^@BO$Wm@SK}ja-IdS%^cDwwrAv#owjWJUAKdARlhW$2`1;1jR`KRtVEG~0MtJ*X(pHthKbw~q{|<V1T2#i@-yo}$$c'
        b'V#lFA&jjR)yEEtu0|bR%SMlx0)4Vw_5Ks+{^G40^8TrjWduk0`*?y?2deTvM0&DK$Y2}A3nQu04C49!k$6{X$|Z;`1I>Kpa<'
        b'`dBRji1wK>7^#R5)p@+6AlY@WziTA9Pp^R#<|ioH0P%w%|96DUT+Z2eU<8YT3zNuuom9U`32Mg*GBPigXP5r<aXj!tfLa62l'
        b'Ahrk>fj-X?_1mL<E6EyGFMZaPV6%FIpzPwanvcN;3Pm5((&%_=zlG6KjQTSfX;|XB#@jFN}e~}KXuF;q7qV;10^JLX+$K*fZ'
        b'K)o;i<ugNdD_~K#zh`WxD~%p*$4_zl?*Jcuf6G%Fm_sP^xt2Z^wa3SlK%vhh>odZxQa_Z+TLp=iuO5(HGy=)IqNi4#HBn$y`'
        b'7_x)p5`D0$a<}2%#e=+rB)5`VpB`6L>zFaq#c{-Q)E9hUw>|J8{NT%3Nz+~*1w1Vj*Bx7&lfk-gYD*XLqGkW@u08eII|NPIi'
        b'T>6?GLf-Rygq7xYvP$$by5-r`UM=ju%l;M{8>9v~*k|P)O*TZ_;`&9PnuFP7~{?LLG`NBkhN{2-0o*FnVkeCsZ_`3X&%Ae!e'
        b'yD*23b{gI8FZIS$*SBC+$kdr=S*Br3o2{2FlIo)R|DKFhS*Bg5q@-Xeyc7CVr+7G~a|2c<nC@$j>zzBJ9HVBLRLI><4hMZQ9'
        b'MDZpLe89FMh#*TjYrFBvK{nvk&2>xO+#^*aC`J^K2;qn)$%Xt__HKtb!V|~3-0lzXL=^>bIsOwxU9gd1VR{q(G@-JhzLM|?H'
        b'Yb?7o9Z0noPI2EiAZ;H>pAExlb7i5JtB+Rn+6f|r-Jg)rcveb>$u|wT$7C;t<Ds!bX%jnt2DUQQD9bGWWdWOZ%1oO*laP|yc'
        b'L@(Z^KYH<OG&9ATYzMxx%yFNIREVR#jh<Ss^)Yhj{NEGP)EDAm%7!XlVHCtiui1M{c+fw(Am+xnSnrIPw9&<-d?<Ts;W+s`S'
        b'C;T42I0B1r6yGp~k7xy3C;Ey`gU-{bw8nC}Q}UOyH3rItoz6T`tL6i^`i(IhD_~n@?<q!L7uAn}t_N+Qnt`QqR*CCMZ4Cgq&'
        b'&-Vt}-Hmb9ek20>^DwCT+~VaP+p=6~GU5PR-h+hfw^OuTC7Zo9)C4>oG^`qu}%h^x4sX5#LAcu*9H(BRS}Rhtk99zAmOxX2j'
        b'}Dt}F%bO>Pn^;T+Sxua5U=98g)sc=obh_BD)F#<EkN*nE7V2Uf-*D7HHP5WuhS>zo}fw6asSKFN-0fM&$cSI-LGld!C@fc~d'
        b'N}<5?ZB2FR(rZ}0Ht0Ch?$dK@=*=WH(eplQpzvyLNzbh{II!2ersi{E10xKu-O_VdxXnXF!zq5`mv^EUKU6Rk%kB7DgMvRJO'
        b'L#dXs6jJR)|{N%cR{c>?x?)s@){4KFLaU*xhF7Txz>9{9^r(aAkegXI_gNKBLdRF`|XE#=4b);{#E;Ytat#3PWcRuCq3l`ai'
        b'cg{gFamxMm)d%&_jcd`3R^I;@|x)_rR0=u82Oag~`N?yEmK)<XAp@*x~x>s5vAS3G3gG7{Ngnr@Lv_WR)yTP9J)?PUSEHRo0'
        b'pw>!BEh)`{49DVO!aD+(9YQB(?w;+p^ymLnBkwOtsYT8{s0>;zs0Brlta@X3c0$fv9g3!Bmjs|s9aHcTP<(xNKlo<3}1F+Wc'
        b'aW~bwuO7e5);b+j5IKD?-2$(fUowYpC!UBtL<;B#iuOh1=jUH~;>wauzBRo7Mx3PLpCjxRfV(x<!A_FMNtCw9HJGur!-6YJ~'
        b'?kl%}!207d2K}5Us-+-(CT+onf`i&#K3KAJkO^qU7dJ<qJIk{?fWM{dKSCKz^Wz)VCJCm74`w@~n`5Z*f3!m@*tLWZ0O$4f1'
        b'uoqgTRtfHJ5gBVi+edKKB@*%DOUoK7hCx$?ik@4FU2nK(XO}yt!93jPxr}wS>=#lK^rT@^E5{t$f?cp8&qXu*LNI~Yi{N+VT'
        b'Xl#TV1eB8&aG>v%fwv@lt_e$4bp%10@3b&|*W#o)Ir-@T-@-C(le=4QR!lpTWtTdof8OtTT?6d8)f@8#;0?Uv;ajJrploj9N'
        b'E;9}hJ#_s`w^br%PD^N-Yr756h>lg|&_2yxTwrlJ|)@y4~0X9f`rSI6z}U~!!@4!8w8zb`aq@S!PZFo&@9+dzHy810F=LOhz'
        b'dZ$Ce;?!%Q?hHLsq*G}xeh+^V)HKP1)y3XLhgH}?Z<}sTQH0Fxv+Rk955FdX+bnk;L{E&x>+v-glej4j};J5Sf*@jRYWE_oY'
        b'#5w<vfrk3rRKvg*cu-Bg(dacN#zK{kcsZWaeP{Am5j&WJ>0kT&Z5Bhz7|)D8zuFG$N(%bsUv!ATams$9aQPB9=!VsB()MoH4'
        b'}ZK1mHW@6B9I}u|LUHS8XhVJ9enkcM>38R#x(D}ryEL*0FzIrwNnjGt_Q32PxY-+9XP2nEdlu;w}n|L>QdyDK&HaiEY$*Fwz'
        b'=FXPV84K3aVxd&Bg0i^I5L{&wIb#2ONRw7?*E%5APSFEa@>!tDgb&H3nyw*1#lxE-iG-MlbwO!?hJ0pnF+zTK0G#EwGG;AJ4'
        b'IKz=KX>-p57bv39Jx;nEr%SKEUK_|93{zET(Dg7fBrqYvI%ZNd^B(;NTZM@!mdxNl{Cp^Zu<taLJ=3nkfNF8lbFW9DDY9c2p'
        b'IcBcf2wm`06@l@2>{=e$I<Q9yT4iHMi4{*n3wP+5$4x%(_0F6bhu*gQzidJID|8r=<2ca}<P+>LoUm57_JhYptd1!5=aF%Yt'
        b'UPy4e8JcfnMOZP4())qFZLDo<o>igho1v~d{nfFu()vN^&T2MGz8@?dj;wS>!OZ2fotZHg=~qLtt`jBhHyNc}4JmY}&Wpcq+'
        b'ZqbeKV2OZB(%Xx_gvhRATR~CJ!NEi#7F5u`V_%;$#jRM1Z3cSgJu&M2>-=_o;7!3m81Nm&?LKdL15kj%8oPlnJf0tp?uEXch'
        b'nD=qKgXV*9|ISsG6hpJ-PLqPa=)dqIPHC_}2HmuL7W&M$p51^J8W>+!d>I_lce*l{;AG(}hi{d2qPZT)P4VVdHp(N}sRT$8}'
        b'd#;|pUH@#qspwV5>>*Wm5>UnWJ7EuO281i0^BKcjI`Mr8#E>wHmon(5W(UIdt)Ph9nOJ}dy^p=YtBR$X3Ld&ijg%Fz$E3KDA'
        b'2P+RTCBLoKRQrg$8NP*$E=`;G#lg(?ut9wLl$JP5xXu*+@d_5&)Ors$vj5x=301t=XKlfq!Q??$)y{h+$zxKfYduad1W&eXl'
        b'P*`7f&!{gA51jc0%H<xt2*l>hj(M|0p#KwSa`f3gE{vW5Ez*3r0lWMNa*IFhx4@xPM+j)|;~wRclLSa2bm5CnlUC?tSxooqC'
        b'?y119YpT=jU3gc*dwqW=N2M#76*1JsZkbkI1H`UQQCO#-a%Blsx51qrU0b8a|r$vcTt(jn)5t!uS{!yi9(n0!g=cwnoE#pvy'
        b'}Rp|HXIsK7W}<rJIMkSr6_p^)VT`@j{{Ki(kw)lGUh|wS$yu{5gCL%W92SR8GseyZ)+6xf_vcwr7+_7Au-7Y0&|@F-ZwV2XJ'
        b'1xWGL4DLlEe@IF$BCF|t9#?iX*CwC^JDb6m?d8jlwOVWsRwWy=->_RY{NM*j|Vpzu*cDvmyK*v$s@P^vxB-orp;(ZzonE-1&'
        b'OD;)tVhnV9D8>L6qJ0pOT2u@??Cn8`Iy6fqZ!8QU^y|d$z6ENWVUqGmZu}_YKVH%~o147Mr32us2k)hJP7Wt^F>uG~WfDU!0'
        b'=LKAlh7XZknx>9E6%>oYH9A_8b9Lmw%t+x2u|AiDa+pem6lhda!X{BbgwGY8&Rd0P383-guI$<w101Fr66bOBW9Ss6!Gp@E='
        b'JqV@U*n2=)VcRRQ=swQVX!;%83WakbD#*z*<ZU=sSb@r52kpj@hH<#&Rtie|36(YsEOX$12@)kQsLOo9o-eY^p%@}LlaaomG'
        b'P*56g~f-<8l9+%@mk1`x$2@VO1`)R^$0Y6&wD4oq+#+PQL;(Bbo3~n1!7g?b3Wu{-d=Rh~D=<nD_fC171g?;~@X~jo_cTF-M'
        b'}rf*!Kp6-?4EG~xdXL+KX)Z!X>7?#gdOv@nLTJ?IJnFiqF$jZ6Cjz<u)SOvz7Ah5tGqbJ<e%>+`8zMgpXKQA!VJHicE4<{xC'
        b'aQR)3VfDzu>T*Tjz(m{mHj2*udy>#*pg2@sbGIA9?6A_BnP$L(CA2XQ%x>|j~sY!YK(2&-&{l481eW*IMBiX|2B?_C$3U?pr'
        b'iDINMQnEb#r|9DgFz>xY_hlFQdNq@<ikG2VT3nRX5MV5g^Ze7nOV!>mYO7K9>wb|g=DPbFQ{I69Hw3hBGgV7WV$7KO6WPOaM'
        b'~E+IsfMSuZ`0dr%I8ce(q=W+d2K7Jl$qn_#>OU@t-j8cIpa_wD1O?1r3UL#I(EqVb6+SP%yxbL-F|Ox4Ky?Vkht@?qmzP!vL'
        b'svV7>eQrLhYS>8Z;6-K(sRt6Mj%SNui|1bLZ~Q=D7$&-gdlL(9epeQd`2lmU#o0Jr7bW8aI7zbjx4^fRoOR^ls~nND5G6z;X'
        b'A*PnYOnR4LrqfTv3rbVSbhN_8^HLTkfm=aK?$(i({=9C6_8c7cJxZ*s$$TNvQ0+oN(VPYE1|x)qd9m?&_A)M1a^Gi`p15PIp'
        b'nuALz(0q$HI-11#`o*%g1*SuX+uR<viAhF8Jn27s9gbwaFk9BEDaxnDpV5C*B2Pq$l)XX@+KPL+^x7=0soXusRib=6YW!7C%'
        b'%n!ka++RNrQxP=AL+r+((6Sm8XROMp!u{LEZ+mc5BnZuH?!3$0;7-+}aplUb2?JSvTP#$+!r@Xoku+V?CZ}>RQCl1(QflO0r'
        b'B~tD#|qK(CesIt9<QaMz^0uXk5gsjnZS<sihQ=r5`n^|$i2M+uT_MefeBA$Z-SWH7T7GwbPD7`xu9?_6aMZHDRGtZ$Otz~w4'
        b'}6B!iO%FEp!4;=&Af~eI$j}1&+d^vaotpw;mVpX+AjH#>_{gxJ|i_J~ievo&eK?mx9)ENt&ofNV#xyku_L-=ze(4^(&6z{m~'
        b'G<XbI6HvS`kaSJAjcX*AGM!oZYm3-HxC>)I;}X+W62k!@YvPg-cKdK9pGr_Uh7CVeY8?o`RRN<gy6@;n$YSR(=~=gnOUEiGv'
        b'&wXCRm@!06;M>|Mvl&vTzFC%~B?f<S1RM0wQl*UPyDkO3At2mqH&=Rmh!Ey^@MlUWr$c5i+ZS{H}fQp(G7$vUdLNf?F^!$I+'
        b'K_IfVG-O6lp5iW=g7X4e*S@Pl<f~iq9&02};Il66C^k>=fl{UD1qqd05ipt2OZsMz$w=`QN32P>r%C)G6n%5hEf8zvhQ@QoY'
        b'ofRCZlUV!Y1Q)+ACr)0qS`{F?%aKFW{#Z#G^A7^AI>Dt0Ul3O^$fS2*+v!Cx)3IR=RwES_9B(8JN1W&1fT%fH%;lf#r~j$;A'
        b'35)KC*X+Ajs(|{wVPk5q{Qw?sysAP75dASk9+P5nCYo0O3Gzc{zb<-8;@K?SFpliQNB;{?XUur4uf738Dji275$4DMDh+c3&'
        b'f7PlO7{%(eWC>m)btD$dWs<9<7uWBkCtKWfR3nF&Ki{nvFThhOnRrtl*VKjq#0V8m&O*Prgh|Icmhuu1Tw*MyuC6glfwIz(m'
        b'YQth%t<jVHUigo`p%A)gEg5Lzogi;OdgHu0p<k2?tzxy@iDE>-T%F|!_l1-o{HBj=U*;(I}V_2#xjjm_}?LM5f8q^++4QRW1'
        b'692Dr$iGi?Dd*33(>LBLPMM-=Fd84JxgzwPjtNUUnZI81)B__TNZruW-otpBi3+Nr^08HB86F2SCDD58R2^8+X;r1Tj_Z!lx'
        b'ZT5zFv}waiTEYWjU^7IXj-(d+7VkXs1j4Zx~7?wN~C@8NWH>jzy_tc+b=4lBPdv!|LRZ|Yg+?qy?rXF>&}a>Hng6^kL$u;%`'
        b'^S0li+WAs=C$-sy6uuP>zjR#QC@~IF0Sl>0=6x0*b7ZvPad)z<v=~Lm{Z6i6f}jM{q!1<J{LiIfb#6<7`ywQ}lW(E83OR0L4'
        b'W$Ki1lE0^)VfbS@1D?WL5R#1nMa9}C}EL{(r|X{{k>iw1UQ-c*9Xp0?=1FyNt_W?LoII?ISJ(1O2X#^KuNB&zl)s%n>6P^+2'
        b'qoG35}-Sv9*Fbn-x((}(b{oms<i%ISD;g=zR&8twW*(QR(zb*R9_044!ak4_n5%f^{Z6p0DbqU-mQ;jwW@MLUmGJziXoUomf'
        b'-gqdq$juggCC&^##h>GJr4by^l&8(B8_5#T+r6w?-l{o+s%c<XVYVqFTv^n-_o2UWEgC%FF0ti=0ycBf$WrM;ybeOm#jgXOe'
        b'z4Z7L8F?MWBb{y%;0EJ_DOxy4pxdiIwrqe`EK&vMxkM%RYkz*Ar6c>C(8XqYvm#5dNY^M9vyAU@{kvFk<V|=6eZUn$n60uoV'
        b'M}meDt|L9HBbpU+E#RD84v)055t3Ty;M33?=VkrBKM7YZq=4;p5I#=K3G+Q)Oao4}zsrq#meX$_<jT{!d=8QMLJ4vwYD>=xh'
        b'&x=&RKiN2)(@!OzdR5+c{b5wJaU;9L0U0s<BWc<nt;PcTw>&HMdu<2%PBAGnrzgcC39BDCUu%)lq{JYA-R0+C`<wZbt6M#k5'
        b'CR5oo=wqcUo)z69jQ8SR(CCGu{DK?3^Z?pcHXC?aI(V^|R22rg~kHZF+Y2I~BB!RVd_{};0sg0+BC?r2_x=w-!uHWPOEAH)g'
        b'{O@d2Xhb#LFH7)9jrL9)T3i0~HxqL=iVNv=8ua9cJKX_4q*Y6CFnzCR%Xs-qgyOYG0^|Aup459Vb7N@QG<;$W$n^*?o2}o-P'
        b'vH@E-sTf;s*7SU0-_sdx@c^(xv_Zq#Qjyz@xxS5W0kkh8uOVDsd|sRzucua)0E0aRtb<$H?Q|;SA-lFDT;WNKRY_e2s-knj~'
        b'+$&62T+zzTywj=hTA}A2GaBe|8fN?Txtg_MJB`W&Kk%vHU-m?SH96#Q>sBm3xlL1W6Cty=Tws+uuuy=TDqo9Qx`}hXe6b`%h'
        b')HOi~(5VDWQF%KHtkxL3o%23{`&y6+peLMUeaT*uj&*#8d2dZ)cz-jAmqMNrqE*G`7jZ0LH$J+G7HQ{nZ|?5zvKvR>eIiT6$'
        b'ShfEZjc^}BWI&Z}ejlT$Zy|yfdRYn(BCZ4xsNlMslr@n{VZtHhPH+(|YJ2m=1()PRY1(UZ)L7(_G9nZTS)?Yt2a5Ga(7S0I;'
        b'*l3D8rnn9DNy~d)Ly8FDc*3*q>o0Ju68X`Qwo2`{oAp6&yZ1i*u@D?;#D3oK``Rf8<!Q;Rf8xdhCqi+RYAyjxsK$XG&b+<V('
        b'5RcshnmjgR`Yzc%>1cevpqx#ucyTxKUKQd$OKpRrw)7!)~g1q(iHiUGi*0u{*TqwaxJw6Dj-Qu{q)e!Mod(DY&_E!Q=MXzij'
        b'KO&bZGq@wtWx?SqC`PiFA~K3I5u_4HCP?aFo3$tj1J*^u8ozmI)FEL?4y*b3)d+FFQi^R0>lzBaf)`Lw=(bd{kS=xV0+3ny>'
        b')6dFzL=nKu;_n3>S2qjI7HESTh%uwrkq#sM6}`8b9=IoGAIDi@<iHwmn%Wm8|F51M%Yg*}gPKBe2wQlTp(ingQ)fo<1yLOb$'
        b'=TtO}&UE%ZWHYO?}YP{^fJaoY}lo1YxDBnIk4TMz~6oJ3pwQu+U9&+n%i(g5XW?XfD%(n8AO>6kEau!Q<Jo}%cNyzAV)N$a<'
        b'Nj&83emkR*^_94CG>I*}7Thvn|Lg?iR2Q`kRpsP5<U+v-Jbu*9Bkht4)!{fr8!I_gHjO#6RKj+(OMCe`6Y!Md;q$ekLb=ay3'
        b'=kU1e?ii6Eic8Q!+T?thMYw?|1GlrPm4~jrIo1ChcjGYRwt6wvHTeaf!F~ThQ(?ev>Nx@v44GrKp(bos?DXCBqaAJ&1*D%SB'
        b'LTOPgy)eZ`Q6Hl4B_?!<L^Kn%*On<7p-a6N&f-d?<GDhWQ*(UeOUpb(p#$MR%TDyq8~4g{MHRbk$Hb{`{j?={^$P<uDH6pzy'
        b'=|t}Q|Y9!if<cE;mxEhB+wwAHb%`*!0n$J`!?Bk`M?asP$Ej+`5+vtn-hf=3(ew6Zzt&x5V!3v*w(90lNtIWYZh=XMrIWAIf'
        b'!=;^{lWe<&sA5XhcsS21iclB-Vq6N6O+rE0f_zen0W_g4@-}{ummOx8uiv+6%Ibei%u-}&}m>*L;BRCmU61Epd#UoA4$g@?g'
        b'>Nu(+cVfxAoIcMzR9@>i@-qL1;{+X?9|*Y+@bQ=;#r@okN{mlhZmfg&X{M0As}cwW$o0SkO`h8ZCFr?0${xjJ>IH!>ubb@*9'
        b'V(@G|Dnh+!Ta*3=&3B478?_Pd`TC>daQpRkvl57hLk_$izDvZ?`Sc1oj2yXW!IN*Fev@ng*Sqao&sev&P}u!*SSW4!f<uzef'
        b'G}3HxZ%w`)-x9u7-5z^idJ)92+y$;KmV?#K8-<X;<^V1;NAPz9-*S_;V+yN1>sV5sJR|2p>C!a#1m9U`csut4y*gT2f|#Nb{'
        b'D!m3@U9CbRwsL&FgVZ^oKo3Xib!8hw4*las!rbkFqXtC%l1MJk|uTka&^AX<Ed3`>JY=}+V=C@mn8WtAmQl;bRcv#oJLs^Q2'
        b'PU^$2Xv&nWB4j5Q#KG5U(6;W|bJATfjH(*gHrFdTrMNv!VY||ZP%wQv9AgkS`f`cr_%nF$-T5ed(QE_tM=Hvtms~snVj-J+7'
        b'>4!sgEjDje-|B+R7_7e&gl!|qtbKX<><eOhHvp?(CBq2+5hIHCJLu15CiJx{LNBevJ6u8irhj!x{3nbkcebZ|N+u9tR68|vy'
        b'~6`~@LA`zOXv#i9?%eG=cw#-B0!=zuMchA2U=KsO8k)YM4TR4zZ$SyEDgq13nRq)Du4JAglJKw?4~<?m4j3~vU^>A>5c6qKV'
        b'&02h8p+0;D>`g3BTvk3RjIsj*Cs3n{BrUP{yXuUb=k=%jJZehenzXkwLm((Z)!7A+Cac)v?7>0`lKJYreDVnTTCz$0||epV<'
        b'Z)&V=63udE_y-UG3q!-9C=SeotS`%O#y{}+ww>%YBh95iKsn^A5{LEjs!SI@BjFOb~ZGsKvob(97mbf6%jZ8F`4ij2L)IrS6'
        b'DfrqI6!1RcRrSbiP$p5s+ye_2UVs*!6>PYL!`|+~(Z7xcY{+?`eb=a+GP?EqI#<k8eQM`tBy}E1lTAcy%nuOV>+D4I8=Q{Rt'
        b'%K9~7qW0J(_bck$&nl<5z`Nztn!6H>L@EM!-Yr7GNdynQ7|vi+yWk15W>@OXcB<mB+AbfZ03&W3vTD!h-vr1u<(b(#7fOUHw'
        b'8^*H`%hL;?QEBRv>Z-~N6=`FQ{`Vk5Nvv9JLNL-B;jR;l?Ag>3;$|+w*7+A1JCGCI`o>Ttx2jk4x)9Li(75fHbP<W(9%@*1{'
        b'?|wn|O0OY5)Iue+R$w<EANBX7CDX;eKCR$w%>im0P3PW&H+kSd=7e3iGjNh2FBy+(9S#IVm_jv^qb9`?dq-^`+`&egAt?dMc'
        b'+i<>yV>USvd2MQOi7A}4d8_1(j8SKCJjG_h<p-}y9lEmpWSx1Rg`lkW%&&3G9#xG>Q}eDJVqiPL3uh`zM-Xpc(7{3?75v}O%'
        b'cN>@yV0-cEKtTXkiY>!~_arcj3xq}g_?bkmw<KM-(+B=ia-~5H%I)GsALsiq%011k!jeL6|Lz}xz0IU8^|3j8O?bu(pi~Q9{'
        b'<eVPlyC9PG00;60W3G88Z5YweDzS;M*9j1EDof&=Q6Uee%6a?Lpq|kKgwpIVf*#70Vfb^Ef&{g6=gZD@$IGC>Ertv3XMRFa#'
        b'QW--VLSu~R#%>Q{9N%Z+Hv`@=uQJY;B%MxAt@#12-dfPKL=Nt5uo64`ccb|G(<|ji+jRIpZb$@+<&ttsB`7a`f&aa_rH3VD2'
        b'+FNzr}Pei=C<e4QWeK5FR&pY=odm!qY?^WGw_r?%21jil4Zu^mVShy41P2NA=$c9l3Als=Z8}9=R~{ca#6HskvibY5fJ#-q?'
        b'FiQvHe)GelxfhaO=Kau9t}uuCSOh!2a53g-E~zm5@yM%Kpp$Y~CvtnVMjXm^)Va9AI?$}8q;-X_9JMDS}%dbk|5L6UX1=;rb'
        b'eO7|B?^4u-jhTn~+ZepQI#Q%P4rL*j(aD<5Xb1m@c4dR_?x{iZt1rEQnSUv#_JQtAA{qZKmX3(D!)9iPJq^qTMKX-~7QNb9|'
        b'(c#uPx1&(<XM@m5A^%NqV(Dh-lQ{=gFq@4$nOG3C4mkhlNhG8cBUr5H#r#wA>4SLi>1Y&W9)5wRLh^98Ke!ovLytOrwu+-U@'
        b'Bj*{N-op#Jm!OD#T>Nd^JPXjLAUwZv$ioV3e$?-w!P{6WJ0^jz(6@<daAl|*E1^j>+T;sdfm?H#fsN3?E$m>{<+5#5ek#e(0'
        b';jB^W}&XRry5J@zm{&;}<rd+_eMG<{fyc{(`ihA#~PG3V~l7!X0s3g0e9Az7?O5Ns5=R4es5Fe=HseeVZ(~ryL}xd1U!w-$5'
        b'tMo!ANxR<(isWy>4=bA(me;GmlSN9^Y7r(CEw8C|g>-gwuL90D3)EZ(>F6yX2MN$mV-4YxN@2hNcK>Ljzgz>P?fRZ;Q&o49C'
        b'MSEct#oLFx=>5d%$ez^6bXv`V9s1~=DuYvN=QYn75Dc><u`0Kv4C9D8Z(ehvQAu^J{Ios$L9V*{fLt5#r`X5NBRr_TB8e@Jq'
        b'%G=4Q)|wy;ty2$2*fe*<LQhTsZkO8Fn&nR~2`uFMCS%|~XSD6<iK`sgnDM$P$1^t$;IO_4%vPqOWEXz<wG&wr*EbRA$X{qmL'
        b'cclDk{=aS-hH9LlRu%bPkP?kX89>LQ+9#}k7fJrv0TbDJVl3%=tuM#eb*)J_d$#{vzoF4iKP51Q<u~2wXGaBc)?${W}BTA8{'
        b'G~PUcZ!i*Bp>hY|`H0$jAjM?P<@&>6UMQ>#mkJyhls7e94<+Mn|SIMz?&W+(Gx7*f5TKx9)fuZFM90|C{_TJ@=s}KPrio(}y'
        b'9Lyg<caUO8<|1eG!6IIp>$7aFyv7nq7}?jU2gKLI~F0vXUMXU@{^udDCq+WGWV{~v%k$=x?UThvSdrqVMWeB1}|#gXr*dw!g'
        b'D${mBIfU2FIcYptdqbsepSVac+)qFuTLNJFbTv%^J>p24CpB<1h`<|gpw|pU=+p|6yQZ~lUw&CjgrwWc3n+aPz%c-^74w8{E'
        b'k%VhmWIRhwgW>g9seOB9{lI=p9F>KzaMs7t?p$IQrbGBF8PDlwAb}YzcCK@*xBnpwi`SII-96bf;BaCIOBVepJQ$SXj>UvLR'
        b'sp*Q3@vy6G^5y%S5<Xi{`zwm_}o&~iJiDU16zM>N`J!HAP93f-UVZy<QH_ySIym$yoWzTkDYFmWh|__%*KUfo9#LC>Ur2F0('
        b'8!{^5*usL_pWvSgvx$=mAK4vo}xS>7SFB1h>?sQ{THtVeZNd?pbiMDT0anN9w$&+WcPnFIXGZpMkVk-Bmq@uh;5sV6dT}1Fn'
        b'4WC1CQuyX9{4>qV`>+P*xD9@L4rb&m}9tIO#aj{LO8?(PLCP=2eQ^{Qy&1v1<k4maz00;XFYum8E0?j(lUzgNN=BP9k5SO!F'
        b'k@924mA#ncY-m>-$xmsA&M>@~>J8$k10hgg-Xg~b(0%k3~jh7(QaGV~i;}Y8=W#>7AVKgOnVOs+GT4l*k(Vja6w!{2B?MsEj'
        b'7ADxkiNJ}vJ(<b~gc2ST<%fR1!f;l5!Ut;nSUHwIdBBohE40y^{KR}z=HM<Euy(qz<(8@~R{J#hAw#UgQ5;=rx|3Y%|Hs;!$'
        b'79vCecbjru63H{c}OU;425J0MaZ0Fh>(QLWhx{?BqTIYAtX~mluW4%(PSt|rW8dgq)0FOyq?>>uiJB9&-;Gf|JLVo?(^$d=k'
        b'Z&|KGv}hd&w-0Y{j7m>Sa*g59`8IUpZOsr(bF%K$Nz}m1AMM3s6X#(9;-tbo80$_iK(7lNzGjwIk_Z@bT&H+frrw5U7`T`1w'
        b'OeLk|ej?s}-&exbub@KMI^7Zbsp9$LIO`hnR0?G`Nx88$xfkRE!E{z&AAzoHL;awhv><)BXS6)w&0z-B`x7@!-MZTB^q2v&@'
        b'f`~JM|Ck3dBRs=1`dNx4(sUaJq3g!kp7_`#vz#F?OQ&wKm%dLNTuPYAd4d}gen<3`G9YgoZgn!3bOTvcrZySczWwPv`tehgi'
        b'u;0!khX^lRh<Sd;PrsrBCh;{3JsTX$j|JI}-pcB?YxsktrV`G3FEfacIJdAj@DZQMCb)MnFV(W?D6=%w;F`YlX7`sacIbOE#'
        b'i^Z98czf@EoLExY!L`#R;xdwI+}JHfnya)p&uenyHkKz1afrlr5Y<}mmSeR`gs#4Y*pcV_a^<xa%L^V<Qs0^VZ;P^RU;i(J4'
        b')*i*z?EN)O#<@L=iCT+x{XXGL;p5ndi8x?*jS`PVrqq(~2-*YkKzndso*H(dgJ&e*EVM+_B@7Ipx!-<)7Z+c*UKlTR%9!32('
        b'Nm11S;V&_????zhjZ$p$pAjtf7QTNb=_1&s=4XS^|jLVh_4Zs0^m52y69lmW{?xA)K&89HFNe&Kh3GQh!6N2d9Tlu9EqD7bu'
        b'(X<NT#6>8DA_<S*dWe+d6#=YTbr!4P7?q%ga$%#Z+9L+|)W<dY3N4L@JaR6y3+SyDyAIT7b@bC0uPL31e(9Zl$rXTsM9|HHk'
        b'lR2NkEVl=bVuu=Pw<w}-KmEm($cVy@J9GwdQDgO!ovfYIGw&vkwGVuyhU#(yd2R$Gl7&0HPn`NIY$Z0@mC-^3dCs@}EaM^t<'
        b'`*0a(C6Z4LEk3od5Pv;PcllpVe;ep1U1C67pf%qL+2snyFy6SUIs8oB7e^Oz0(#01V1^XI)!#@|3i(d4$|Rje+RaXcQJ+{;8'
        b'j`SM+2c|5*k=X$!sYGR9pR;WSnvEyyW%ZKMfI42sQLqK8^aiY(wbtb-c>vuMzm(II5hH{po#nDD;B;l(bRvBpGGH!wflDIE;'
        b'yjULr9aF(sbxhLnBotTZJWhXG=3Y|;yU7AVs$fJ38~i^6&%WlrjFUal}5J&dKIw6GGOgD}nBXOxv!drEF49c`2WgV(AnM)r_'
        b'bP7Iam%9FqQ5<LVaxkc*{$TlgE?a+BZMBfs6ef@l}A8cS0po`B9;^l_u<?7Ef1tHxZlijYdQv(D@r=fHAt1Qn=^k5o`Fc%Td'
        b'mCM-X8AU@7=*s*sbCRiKd0$PUKe&)Qd14-qej3ImE4BIs%0^Zh3%kKhWf}<N(9~-`D;BU5`PZjFV0W`02;<+0PVaoVrm7%<4'
        b'n>Pp5`rnKJjk@APXRx4&jEp=Ke_C{iy8x3*#D(r`^|mZa!t{>+86xhS@}XLN5`(C2pY!}xAZsaqNBv({z*EBm!BQIZqsvN-%'
        b'23U9Q}298yZ{X<TNN9XV8)6Apd4Ns5yE@Ea?5zW;|r72rm{Ha&UI|Thx9k;ppuJAAM-F$uFSwTZaZ*zNd}BdML%@)|toofS}'
        b'rIm%;di4Y;i9IpTbva{^3kYm;1b%-ew?+$9M*Y!Jk~=F~dMpNXIdLg>)Rc<7??qgAx1KZ-y#DL%kr1AL`qbnE=OU#>V<_5NN'
        b'<m*e^l92E1tfBuzGdkq2QImzW^F{2}%h2+P25V^Cj?DA6{c9g8?o<LvD40j0%z8O}k?m>VTP|%l)+;bUZ-<occcg=nbVtn|#'
        b'DH?~f(NIlYyVR)7vm-$tL0>uQrW?XZKo21`CWdQTp~0HE)+qKjTmv7bj(4;o(8|a=m0>=$0ifU6Sj9&mp&;t&1tr`Eiv(!D?'
        b'?69oz<Ighpk_t)w)VZY_k}@!k-en3VJaK6-`S`7)F3k180hh|(LQUt!vvYe4rmtTmK)$;e}P|7kd|K~2UM<++qyn_S^+}65Z'
        b'9s)H`R6{kn%B<{&!Z3I37y9)~IgUFmH)aEsg20IYc$eg!98|JY{7R+o#6Phrp88#XcbcH!ta;Z<CK3KFeu<9`fpSB-04ayI#'
        b'LTM-VP-0yF7#susJ`d0|7Xpdn3CfF22?x(L(Vuvd~pxkC5q?C~pS^D$DTw=zPdM_GBLd2AV~Z*(|uJ#Y~Rgg>3Wc7o&5KJ?Y'
        b'=sP@PkU#c4B=~n|w=liziLw(jjN|NDqD=Q%lg;904Lf{&hx>yUHwek`u^_F^~C;`<SWqDLOlvQwE5CKscSvdzzawxz@{bxv{'
        b'd?yTrAxFBTl|l$3p8(3+V{(p^fLfHH`8K_f79DcsJI)pns5Y&L4_ux8U1WZ*&lPepiTbw;TwEjoEAhYq<<pCj%e=_>=m>X7D'
        b'i4(&b%xFtnI~~n^tp;{K1A4c{lcK)(WlF)%?g<&oNanJirkQ?ywi2mXMzEy7=&?l$EB^~K#zTymF~MIL>=WlUML5FQ};g8N;'
        b'`3a7gBn&1?Rs**e6?jP(owd@<wCjs>%;^4JvTuyqSnk)e1y(R4@BMjSfcbo=FZU=^V&MuTvtmjVVEp{X)qh(RDduF}b9+=Vx'
        b'l%VuH2@%?~{3Sn32+o=6P6Jj}Y<%%dD4ynGW_<^|GDsRiPpYD9v2t?(vk3iUd*%4<hJU#j0Ndb%r`a8aeqqlRp}8v)*<ED`%'
        b'cW*uSHxc!Ajoc}u})F$Hi!D!OTC{0*YBaQ=>ctxv@$X*t>Po)LPemMx-_*!R9m`UK^!S>NuUhl3Z2wqsR(&dydYZ1Nb&Fm}>'
        b'oRK)UFy$aDiJ)A`rWgV{W#u*JL;N1;%S(4<=xB6ccO#CnavscY_LJV+2s*s))9G-N1al=QzOIj?hUw5t5$0F2LJ-(I+_hyJU'
        b'p1Nfoj`3qF9ZXHiTAeda}*EQ$bf$CiBSG<BIt25zg3@#cTquux5QEr3=_T7i0nDO35Q;~t&YR*_P;|zzK$_wi;>Z{yDP{ok*'
        b'IcV6L|XI2J+9)HXgh>msEAX?*B4<+wv>V?#W)T7^Y%94K8uWB2d6EoU=Usr8XWUo~voHyX0{M%goy+zRrc|u(}>~ze}^*mY)'
        b';aKN6KU4+wHPf+jlrdy?s?=g4HrXHCI?B%AF%ypGp#K;-s8*7!fQS<vjNt^{d)`PO|a+h=ue&8Ref=!zTL#FMbq4o3w~9G)M'
        b'iM{zbWdgtQN?f8tR>ZdZO7m!VhSG2FjgR)YcNiV1EoDhDp^xAuxJ8dhBS~u8DCUDFk=<XSIa?-N`8^E;GauRpuU&q9wTj%lC'
        b'V<ZlsV|4HNQ<-E<@QUXA{VNe0NR*X7^yIs$*s}j}W47cpUiT8G9--4JvP;~FYMe^(w#(co?t9#V32GZ#%URPip#0R%YeuuGD'
        b'R5}wkn7oyo@xZk3oLKD(XQsY9-(G|&gY%wap-U~fHpiCK~t-uSsefS|JbqD+0X<n?;IZuI$dBphX*5CUzIuuzIwpnPCC3$(!'
        b'K?yh~KlB<wDRT@O<sNkESS3@dWhtML@pR?uX|dWv<8KbcfSE=(Abwre;`#eWA~YXcqVfIUenRV&Yi8UtCXRce*qkCqSBy%1-'
        b'UE9xq8Ko9!9x#{CEeiOmDE{L4wCZ5Q*_fzM-1NncJsryjKvcb&b>6de&?xBe1G6U*k}I!P~d%KWpQbrNv>lia4)_bYi#;Z}L'
        b'NoWWQ86|8I82$ZkS-QnBp)`zBf@mmxwy}*MZeyjYpWVu$j|H#CE=MVg>2Y5fK$!u^WJ)fEl3T{4peI2?ZzLk=4ly_xhe%evE'
        b'jFIdv+I(Y|N+-Cn*R?#7UEds*h~IpD{(=8#1lTHt#4#Vvj028@?hkLAD&v9Ab-9GCyNZY~us>QlgTGpq0Y3Sms&?+O*G>X8Q'
        b'*(d)^#_rfp6=U`*}%69S*R%RS@eO5mUZ>gCnX#ZK)COwZvO6QA|!OaJ9DIVk{PTVxN}ZF&8(TaX-{BaBvF>QMa|gQ_Po6GR}'
        b'T2?8(lL2D3>Wqp10!FhZp5LUV)R^eq>mo$8cPiHQI$6ZuQ#rHluvr$p^*gXCF!wgdK}LM*9SsW{D72GZ8TXg=?wVpkt}kbu?'
        b'4c6k#G)F{1l+It8}_^w3?tX7a{Po$vgZ9B^Mx=C<iS0TTSckFJE+p_L{N1~y5VDO4+%z$TWFqqfW;9Aua}->+-`(qe&{zPTN'
        b'GIV=jbJwyZ2=6JUw=)PT!r}n2lnE4^u(nP1u0t<xd%8hs2zk!2OLP_qTf<s9-)VL>5CEgVJJHHg-*<w0Qgz|EdqZK2y+64G0'
        b'A~LXtV3ErVd-!*Mh`1i%g$Mk_@6PId7Qw^dPK`r`Dc4U^A(WqW<-(X0P_E7<qJ!szEm{!Jd|qyOnnanGY6!ov-6K*8HBXL4`'
        b'Lx0V*pNsusF)O!rv>5M`bR?z2lIhjLgJ`o@9zD;nlhEUJ+3z!hMT{SHx@{L&jh}G>3(5+w#^z=TW&84*RcOVg!I3vE<Um7h6'
        b's9kvL?|`fCU`|M^>FRg#|~teGk3y+F*vJSNeLa?>eEo+JmmxEB?9cz*x~obHhe=1b$0ixIaK&9#xLb*LJKQoF*|=*GN%T4(z'
        b'cGqu02Pfc`ByRYDGIN6^Gl{B!tHE&xKh3~!k{`s!hv|8BLUDNTO>=Wt}R+#`xc1X$6<I_9pz;aLa;F3oj32jVYCD?Cziyw#8'
        b'qLe2X2h3)Bwi!9@hcgBC}qlIHl4}ZIwaM$30pUPF-y`@Q3u%W4d=iPfnZH#^3(f&V4$M3ltuAC=CBJmLVVd|Dwbu(p;-Vo80'
        b'2$dZ;c4C&3Je?DU=5DbpWUUv_m48u9)a2_P+-mj*3Ta&eEptj#VR_=Yn7rNx{0My131-;toF;IhG_+hq&C<kz_5@I~$&3d~u'
        b'AhlO=C_8<?UalSE4(kL?qJl7+J(<4TGubY<2NLR#}6FE<G@tW)amicO}4Nu<Zujo?C=$_|40BijY7BLq0KGn!~P5FcW|Hvn('
        b'h$~HiKe&7PTX`RdM6N#$OjUk7%95p=ME)_pb~P*1g=@`Tfs0ZUYtV$Gqn|Gw90BKlwX-^L`YE3J=WqMj7-!HOE1^TWv3%v)o'
        b'L<!Li;-;f-1f>?GKg)Nq%*N{}Bt^QNcPKu!)OXS-*`8R+uh;d@7$;;yi}7YJZ~`MIxZv#p#fA2JlJ`_o6F=rvw7=FF(RWrBm'
        b'aIT`K^L*O(4_A630ZeAB1gC>V*UZ#FRA}b@k`x9EGIQZ#WiY9XER}2fV9@V|`O3V5aw2Hks;TiIfjg_+V7T*@|ZlGuR9@*CL'
        b'S%od(mAViZmRrwJ{9^xiP!Uz%(*EI!%L>iv*3iLQJa94U?Y!^X=z0RQHrp6Y@7Wcb23ynWxhu8mUlF07Pg#NYvk@)}IQOH$p'
        b'l1KR0|@l08Kq2SU6nw<<}0^P7cDg;f@j*5r@VKQb<y*E0yeDNm(h{h%6%D%*7@=TZem#8IXYbLyD(<Fen0h$!y&|h*#&aFIM'
        b'&h}lOTY=CxaUl{D##oA#nKiTQj{8JyB6iz#DuWa-UIWoeM9_=zVb0#=2IHh^ArVpQN~6Lk{_^2NY93rJM$0%;qCS$NG-IO7X'
        b'Xq5BSt+DDbWkNjr$<n8;swS<;u}k3<T3^0Xo1vVn?u8{W8lTUJkb&Zc5?$!XO-@W{~g{rdJ>#qg1k;Q^!K)(9L7o=y)x?!j8'
        b'b{deBeD9vjQI4X~2^qMRjV~HG0+GSBHjhXO>`A+klA@aoafREd^Qk$zl0f;vewoQHGP=;zYv-^L1f9;KcFB?Yko^Yh~Qc&2y'
        b'Vfw8&bjUBr_~8=~*3m8vUcKRP7ze9G&+umq-kHIH^V3h=Dq6?2fcdda@*#Z6`P71%rr?JUFt5;2T)xSAhz?ERc$oQ*h_8&MZ'
        b'lsG9D3UpT*>5Y-cZ5B#(AVwq)&oT7oWOYNba2o~4vLzK4dcDBqTgnuf0Yi=r0a%632P_<FOEodk<(xXwd_ZnzhJllHg@!uSS'
        b'H<|A;R!Kp9Oz71rW&a$t{C8>o*EpX+glQoYRLTBTZ534$*Fnp`(@}&*6(F(Fz^Q4q+pdR_S|UYCX8v`t(ktfnp%Yux}<8Jbj'
        b'<NoOtp)uht5p0|og7u9rTRBGfF<Ig@_lUypqPdb0$m&w5l3`*u_7noD<yQ*_i!kB_z>h??|GMhzD*A(&?~K<Wu0qMTPl8gkf'
        b'3%Ni^!_y|CuTZ`JCIRnGR;j^ClBibXymIO5axzu;C=@^13_@P7gdNam!9NhR@_vY{F^%N>x>NZVA!e2#18NC=X9vv=i&^pYE'
        b'fIB~q|CWlHXNEU$cc!gXZtzK>ptx+Bn$1+E_*G7m1{}5O=RZNN1F-tj#%j|XEesLLyl9CTJ3mf_n8!01J7H1*Xd<y3I)%ej{'
        b'eWERp8IAyc8Y<Wdb=e~Buxp!FXvx|ff*V<1R9Pyy-Y|k6=s8PjnhUx5S)%M0LewZI<_ZY-&6CbZ6i-35lqEzrL0vU%R<<}3J'
        b'0I<*F8Q+uZgE-dE1YaZ^6SKOA1#$ntQpg2U!Nz6#l@hYiJ>C(phXf0mxs4jilmlbYQ>X<M@*SO@h!+^hApbS92}`wZ+5DTtg'
        b'+L5r|u~X`=0?f6f48_#_?l52+l3byXQ#{%ky>!-kgOEQ;Vf0qW$88QI<u;3iY(!d=Cxo@#~aBIw6&>RMgUnxn<}bJZ45<Jkw'
        b'@AugGt3@}e-L&f0>)l>M@4>^7u+GNTcr-XxLNt+#cm6FTw)P#>uloi5N96B-(M;2J%z?tYu3m8{TfnEee)%J&o5Ctetls<WP'
        b'zCIb9>tYfThWlI5uk%mCZ5A}m8>IBj?m&~ERArDtf<3zRtn%l|Eyys0c09g`@@09m0#8*Ok!qDWH;4n(T?c3`_=&KhlsoJ=V'
        b'G6bAx4T#zeFoBSx+uj^4;@|3=&7fJ4AFPB-D(QT_O3j&DI3bXrrL<Wb{|TOa}wK40t~Bgyz#;M^I1tu;jj8d-r+ME0q)p`HO'
        b'QTP-r~p4gp+{8EMuxlK)f*=FG{{97*?{p%a^7v^?ReLxU{@E^)SeLfAN~fy1yrV<uqloK(FU^(|pon7no2I`mr<JQk)$WDZg'
        b'6CV!vU4K2!Ru@KWIAw4cM`%UM2(<YPK__l;NNmbde0=?`7T02e;YpyP!kQ44?Nre}_#g+H6U%|*uG_G|BN?3U#`)I7++Bk3F'
        b'kt)`jeqt8vzx?i88lM}V>H%KdJOF)PE?$+BR5%kgqx!S%4>ZN%bM!2nE%Yl|lVb!k+2>%7zqHEQ5A6D;;7?MejX2(&pzqv;V'
        b'7Rv!!Z}&hT&z0r0w)w~SwX!~A6A5_J`Rc8WI&&rn5b{XKANZPh?e9R)UGerFq~RA$OaETqth`$NLqGLu)|K6iPJ2S6h@=9~m'
        b'E~Nc<x1frLPewGV1vnDzX0%7c=3iJFY*-qLTpO8^#M2$dnxbev)*51G$Ep@@T$9XbFOXlb#vJN$j(H1#?KhSz>^=k80c!2lN'
        b's-Oj)U^ObY42(@zfR1%quP8Fi%uw(?`CK06`&C5x&BCx^y^8wIi4c;IB_5>=M2gO2pBsnn`WuW;X;LKl0;eeN5pUJm46ht$('
        b'zE;T&`c(a6oeA6U)+<&;ItavZXX@X+cB=j~G`52z#mkpMnzs*j}RrQuiKJyAqQ$;t0-@<6(WR}6oLdid{wA#G16@ORcj5+(!'
        b'eIUK=ffD`-9PPNeR$>BsQ``)WFKPiw;SoG))bNX6SYzdH#*qiak6t~YB+UDOsbF5Wib0P&T{CP@U9V4#R0HL+0MgIFGB{~GS'
        b'8H=&IZM3JL*C}m7?M5qOcYbc{;efU3cUuyidToecv)wV)xls#N>Zc_>&Ync-cf`KG;=;qgFW1roUUzenq0yB?b!s0DjgbEX$'
        b'!5`e0j>XWNL%TPtw%>2M$W%t{5!L9@uqPjGpu0WEhm?i>y3kEw;Jtp)!IAAK;Uq~*~*+mR@mii=BM=TTN6YvZ(}mcz-lq@KY'
        b'%q6FQrLfvIVdDEYnUBmZU1l@b7xThqV#Jn$w(I8j=e}&)N>7drXF7J8GW)5H^lEM6HK;%18wxVB^CdrL{v|>}Uxt>}B|;25K'
        b'$P<w22^C???o9GfgY#Ux(KL@zXw?YvE<7Wk5mySib3=$VXH?(cRjKtC@2AW#UXMMJNSR%r$-v4olL<)(#sYk17v(cIG`=?OQ'
        b'r4yYsistH3xQ@t<aD|PWzBqW8oJo2Hvc4}GEn>`CJ$r)Uvrkjn4gD<KCVffF{B%`18VSiON+fs^c2!Cg4<a6#5B4L<l6);sH'
        b'E*ILDj;njCD0crF^IsDOyZo<L$lKuQsM*i-c^)AOI{Zml7hytAL92jrTe9NNERCT%z95qg_(r$bN$8w2hYxOl)BV<R2a2JEv'
        b'nSEcWjWA)Z+=(m$7=)*YN>5!QcN9{-KI?<)1vuQpUJ*grfC0*si(cyatN7boU`Q$*`Na%N-WZ=vzHomFu>(e*6uHQW@1#}gZ'
        b'MCdDsYEkISWK<cZKsKDu5;?bxK(M)*ryOD^#;9hJ_ogO=Zs9d1HvCKOTw1u3EI@^mRTqvf%F-6}8_57)J5TMwF%AfMWH>Hkm'
        b'Uln*^0*tVK+xZj5uU7UY0%xY%|{%A~+54;s2vIOX)QwGuEmYCgr8^WY=`Da{+sUiMAaW2RQmrt*f|s2LhHxT6g;GTM9jVfet'
        b'Y8IqfoKWS|fvCQK;O6g=2&g>)qts-|y5ji4&B6H0TJxpG6)*vHu!N+>kIiBLNrPlm}3av5?3-#HtS4RE;&>i&o4SPjA2~EOo'
        b'7L=+c65xinPABVuoD>2^XIqMfP4?KsSG@FU)p%WRMIaC*H|xnMNJm*IQzdsFDP2yvRw{DAhh1GL)Sj0}*-&q0kVx+*YFMbr2'
        b'VGz8y7QVPwv-zld2ZKSlR=}10RNEEpxZa-_CZ$LDsKHfO^2k>ve#?5-iyqzc<#!Ny}ftqDNt>AM(EM&jhCq@<n;y#ZYKnQGN'
        b'FpWo`O8+d4FavKjrONJltr}x^O|EPyq*~q;B8;Y!r|WWIjn+3!dcO0i&Zhdc41hW>TL)i!Q<5;lJvAk>qG45+G@8;8r2$8Ub'
        b'%DaJJAw%@BT!SJ@QxjWmP+vn5-~&DsDan0C|U!R)<X_AIEGAGqFb<N}Ivh4LdE55&=orBOoKSOQL^GtZPLu1nwsYH=g4*7-c'
        b'003}AR(z*#syQu{^;{}o|<c=~=tYNXcion#1=OriCM=kGTR~Vd}qq4%7RvPUG;@mc-Za-j}*}J!`L;J2FtIuR1nx1{s1n1%O'
        b'&(x4Mjoue*ka$<fwMq6vA%e-yR!efrIhmZiNBbBK&C@g&ziLDHF=TQ(_>;4o-L8<CTiRSLV3S@}efEAe-R0b$cU<$KM%_9%!'
        b'+Ux^KCVI=fn!pVkDuQtm;q=GS`*c1NLrco<r8(Ox6FZB=77=dj#p~HlW~t*cV^Z$=*T8z9`>>MF%i;9erN0acEOJeh?TgQry'
        b'qA9V_Ru}^7^j#ve(t&h7;SAgm*p+BtSViuP4tM|BT_NY1E10GRm%%N?f$n5AV#=z*aM()}T}rPfeZBQaZRgCDn6uI#C%^z4F'
        b'jmvYaY|;!1H9Gycl^aj?<3{ts*1fCU2GFO*-2w@VpkLl4g8YS>=`eVA2jmHOQe;9$w*G#iINK|vnypYt+}`YEgktDJqtZwDL'
        b'p5}{zc=tP=|4?hv+iXToUn+Y+X|28xx<?%t;50FSKmBc<B1Q2g0-*VucTn?rI4}4<1HZY;h{9{Lya)cySn%6ypEmN(j$C-6r'
        b'7u6*~6StvH;m5g#@sO$X^=-x|9x@Xg2ABNvW)F7o!OLMxnj0;cE!f}|)*N~1(PyC>;j=!j`mWQAG6;-(iGOg&Io2M*@O~XG6'
        b'g81MOnm`2)jFt}_oV7{=tLy}NS$P%PkU0Nj&=(-wqB~1gc9j{-v#=UtEm4B_C9Ki<sdrhsgqeRhQ8B;dfm!5yuQtTMbBG{y;'
        b'#liCj(v?FC^0<ephg-JfOY%W6O)yrl&A(NoE&kVYMs*t2e4#Zyzdj7lzx7YDS2s&mYCD;wTbf?MWNko*AnU(e_X3-(9uun0?'
        b'px<BcJScuI;>=tTa3DnSAQg3rpTEAL;Bg90~*k~<~T50ii^ef`+xr|H}n^Ztbcof?vNiAy3ZV3_aIoA{aUlr<+?wp})4oc``'
        b'v+?tbJH7+)Bd#>q|=X{V-SmUqd=lk&XX&mVM^KDlB13T-=yXgM%g@??=d)GnW;7%yA<II+yQzJ3VP)<D|)R~sX7wa=gtDrAz'
        b'Cm!l%!mK6DLzyoX7pb3ehIjh$VR)pSI~mjK^#@rgJG~ZLKdA57u8xB#Iumit3q8CHuz^l9_D1JxF-{=2m*4!RqALzYR_euc9'
        b'T{I<y={d|F5{U9AOOvK34V8p1OgxpS<~%1Rn7%TZ*-m)Zo}0wuc=VJJ+Cv5tdGvYQTnEpLhmypSK4u_=7B$hE=d-)%Nx!F-W'
        b'DOPc1Mx51P|0<!8V0mWFtV+$;-1-`ArV0tks|R@2+Uk^HhB&@+FxFWE_*;+*m9hgM~d!QSW8Ug9#vQfu^51_HG-r-}c~&m8C'
        b'W<2?V;O|BmJM6<rGk1`<NFY;jv90E5MMW!%?k5%?(MsCq1^^vd#G!$}Q<Xb=g|%|>?J{L%D81SYc3wast+X+s8!`HJz|?p@y'
        b'ogE#gjo=Y@gM_^Iyw~yxH!)o_28mY)rPa}N#B~E}ne=4~|7OOplfHBuelZ(9JqRU~(-PM86ewY>{HJ-jOO*}=1nPy1^4`XD4'
        b'r8Qxd27K8SW;?&UW`(z$+@AfZwKpe&BvzFhUl%s<gZ<Yw&L7$OmK~^T^xu9N5w>ns9pF-6wg~MnuZ_U?^c&mX9r<Ewc@vD@+'
        b'vpOHqt(HLhc%=I0^42N3m%M#uR0TCe7b&z=R$WRNNsA}(G@h~1~okV<RV*&m$zeMMT84gqckt{Vc<k=MZj^>Wqtqfna{3pv|'
        b'hkdRv4epzPUDvhD=wbTCKe%WWMchQzv!^!^Lg)JRfJ#Yf}RjjqZLiI?$LfXGDMI+a72yusFHtb(X#^oRVNx+g#?DM}TSP$+O'
        b'nM4fDLKFwiGaR#de31wG`?=xgDA2LvP>6#H^ja2@*I73x*6#901>s%&?zFgoP{`-9pnP@5B;pI5+HFs;&{SQE|Z!~Eq3C{Ry'
        b'1%8jU}RYzDg4#QjdW9-v)_mEW{X0BkYb^Mr7UKd>XS^v7uu+yp0!E&;n2&~D%4eHL`=4;`AapTvHSn+cKFjAde%1x=RRu)|@'
        b'g8LAB3V2E9Q^YNOgBx-cS-N<$zTUx$ibwX<Q+guQ>^z-p=@=qS08IzIx!ajKx5B=b%`&m;j2snU`pd+ih)d;N2!{5t@>;Zjy'
        b'b(LpwYD49n~>i^3&eb)MRJkIop7#vWRF|x=&#MdrleQnpnJRzW&i!iciED))0$KU`bUA+OFO3c^#zqM&EinK$y-kw61=1-bm'
        b'+n{=!2}<2Ee!VCx&llG{TTkn*_##8^*MNq`X@skvz=|%!;p(Oc$&xFqXOhzS+GHr)mY6zD)4hoO*wbjG3qQ!|t=99p1?z;O^'
        b'rrPU|@%DHuiG#GKX33HJi^5jvZl@5SC@T$+q^6;&ZH@Wtjmm#RG_5qPqNJv69oyCELq1Khn{C*RI9;#l=&r+>9<%0I`42e~O'
        b'fcQa);ZNvyJ(p;({kAF-B$kaaEZhQFX9;hvp<(YSgRs{ifZ#di29+b0Qb16XM2m6GQj@2+BaPXM4&ti$ga}s7TxYlJJ)=)iZ'
        b'xR%_Y{cpa7pXxRvWSBQTsdD(~*BAhKM70QyKfdF@tcHJ(uUFV(!;%C1MR+)KR6DTS|927s>E6f&1kp-d5{KpD?2dNp#ENmyQ'
        b'cqEm!uv~yi19?0NzuA;kE^>8s1$oO>*gahBLpa=pYmsFFDGL(vUlG}*VwaV;-JQ47tvE-k2w%{;8nIrDQCp6lK$oVNtt%{?&'
        b'cm^$b7fy{X4GyT?F{nK%1gU_whCkDn$G4Co)Js#RJiU8nR9_u3XTtW=i_(jLrvc=w`hrD9#`~Y7cde^$avivAw~8bx}h>*~j'
        b'?%Kx6r<q`Bk!e4&MR$lc)%?+0L2a4`De<`GdzbH!z4-2K_UPBwWMM~Ob>bmg4+Ro(l@s&NqBt@U_)N&UVS^k~_-$QSUKlO9}'
        b'snb2(+VYcrdH1{#~=R!NJCC~DH&Y`$v@YT=dU#rvP7ke1{@qCP1qx(-tnk9%QiL8n1nk5-NQP?$O4F<1I;oqtLJOL_B9>KTy'
        b'={CWv{gW}GrXLR@Q1$0$R%WJ}4+N~}xVWPKyb3au!L4N-xcc>dT}h4<1%$e}x%%!Eb%6fDb5HhDXyoZA-d;C%q@MFNVWEJc`'
        b'p~zjMWO^u05(6L#QPv?;pJMAqr^^(n$i3Hq{tyKn7yXw`25T!2FzrCl@4g!x)B~h!1#jYJlCG>;(aG^Fg3V1v31V_UADD!0{'
        b'#1&8XmdQiO7Iqca5stsox7Q&Gf8e7xVBD1k9ZtJQKl19E1VWl;)W4<J}01cp}pK&ZWeJ054bVyZi)~ZWj+5HgHy|(2Onn{rh'
        b'8OZ8onNcLbPnUWpb{aa!InoZp|TFC$XM4z)#&F_$JJKM?`KC%Q&_hvdIPV@0{kM|@mFe8Jd*Qd*todrknUtd>62{aJKSQDOP'
        b'Fb|K0Gpy^;ORCXzi3+jgrJeTb`IgA6ALE~A@?O%L>^_5`f${W!*@F*_u-c_8DCn(cVU*9#Lnu3{RMt)?uQiQH00M~HeKL;E$'
        b'M?eNY&v;PU@LM=PU7cIl(6PMyBDDA$GCl<@=7DE>Nt<@vR5}mDq_3QIY^@epUG$*r*Y@Z<OK~PxmoDyR9vP&Jz{2iewvdN%I'
        b'B_^}|9$;L(K$f`6iioUKk7Ji0VaKJ%=>uglobI)6UIuCjei~`vkdqgTa-$Hh0`jkymdJRjNo`h^usXQPh)F`H)3Ch;=Z4>U3'
        b'wU$*~YT4exSWL_kX^d!a%uqnbw}+7jZz7@bm>?7yH?@v<AxVcet!KG-iW(vRZR?Ar%4$v{JL7WDRv^t%F(b<R5i81#O2=hth'
        b'`Ei|8=J!PxBigF;Ux<>r7OgK59SJ-qRnLOb60?uJz+_g)du>8oIAEoPttGZ?u}PL03ww8Gr9YBub(mYTy^LZ{U4Cm+>v>)_U'
        b';O$p&f#SZOkVF!X!H=lcDc&NcmFB#_czIuKF59M_$Ud@{Bi4}xPNhvoQPCVxDgUKhpH~Q6iv6{jZmQ5!L?nX~RNY@;_1o|F%'
        b'EpKpHE-<R(Y}$dqeYZndTUrJzO;$rM-00)$a3Lsii44wm?EXFIJK6(N&nZZJxj}iqrgfB5``yUk>+LjTJd|bl?esHU_W=TSB'
        b'OHA3vm8vQPoz#V_?l52l`fM0X9Emyy!SStjTDN&I48~l&Plf9oghP~*xvN%h$Whb%D4AkK>(d_(@6HV$K~K*2xCw3sSHIdE%'
        b'b*pC$8dhHxbI2xf5$%|DK{i<$bzwlKST>D5#6SB=w~Vtl}Ve|BaM?Zs`C5(skmkZyEP#z?myC!<7%6eh}cXxpl~-f~F|}Qoi'
        b'aAX*Ahn09aV<&}lfPno5LTLRli&o5Tem96YpnyOOq+Fa^-@2=2X><(mlojqe1Wcu84K_r2aWTWEQ=?*JfWh;cEtI-d;34o2t'
        b'yqK|ya4l083nr{U~oWs~gqh+l0*mB$CW-!b7-90N^0}tnJdAg`=cjvi={=(Odm5*D1!8_N;FB>m-fyj}jvHh1H;9$`RPItyt'
        b'_v{u5>W8Q8A%=w2%_sPrVYZYN^0pHS=q4S^o}P%IU8SLyeGFn`WyS0)Ha`25Go~lBga9*!Co@@Pd4r(&V`SYC5T=OP7juL?F'
        b'C@!+?8BHw)A6L@Q-Co8^ydDNVQewsLV}Byo%!^Qy#+Wp|B2*y=77N`BF3~h{F~et+x$pyT_!nki*qyY19-QfJ;<}wB^9@pX<'
        b')LVyTr((xD@C$!i&xGu5p-6w$giC<c=%J5(t#IefhdG{?l7GtVF~lK^AXB$#w+D{IC@CbQUTA?*5M%j};TjR-FJ!oGvns4Nj'
        b'kcOuOa@3GcqlA;788-g!2fjHmef%s9*b?ho_9sFxyc{5bde!5zL30US<V)|(Bc6W7#RDvM|hZDnPPB(&ym+$dqBVupv>TgR>'
        b'%igY;xIG?%IF*MSHq6?ZW&P^w|_Yt9Uo&UR(2fH%q*TjwItW((&zjNv)e5C4lQ`B8C0KfL?YB{?5%~%V5iU?Ws^4_>bU+X|H'
        b'K(Wpcw{M(Vk06jOoMn_&akGLqY-SPI`6H~J1qY175}2L_*ihC~iS2L3IQ2qhF$AMJ5Eap+zVT}GMPMObv#BaeivXE)6NwIDR'
        b'*QHzXy3zNYb5O<vWf$VvY{{Rglf6S$cV6eShgwjme~7rB3;&94C7c^6E{XnUar{9aK30yK>uYo4+bc7SI~A!D1`+F3!aK`|B'
        b'*i@#)z>^QIVO&lfM~{fc>%)A8iB-H8D62%DPXX7Xum)*mP9%0o%RetIIO|a~^j+w?h{Jd~T9c;@i>?$hED*J@Y<O6rgMqk<x'
        b'S!YUNsoTXTWI5Yx2Kn_fdQ%S%32Bfz!$_a}Ckxcd|wTDak`an%(dW<t#KYu0mS*!=DyQ_#!QJZ_NI9dsdHhPx2T)1{shl^Jb'
        b'CfbbTHJ;vH!uK~x;<z1!cZ{>mPtHtj$)ry2LsA{peclRXX-T>b_yp>-Ceq$s|wkPjRGm+c^BhPGN-D<V#85x2{>;wK2XZHUu'
        b'66vC3pLk~ZYmf}I<ryd$9~fz&e^;MYb93Sm;;Q7x!lHyvTJ>x&?}h+dZ%wBP2Q0T$;6CDue<_K9^|(IEp;Kw#B7z&GeZ=b;^'
        b'$0vJ)Sb2U=l&g<uv~S}W{}{mLICW2h5h@Edjd*qk8=U81xFgjV*-g(M(al&9v)3dXXI)4%xB~hD-2k;((3jm!W##?<Qi0q)w'
        b'=>f?gvt$SM$6fyzumAZI=wcDgr9@8jVzpdXRx?f{EYzpb$Fv>_<#`p_2LD;~*=1y=v6!S^^B2Bf8wLt(_KF+nuW+&Z&5>Q|c'
        b'=Xo_~m!f@!;VWn2Aj-v|?0BfV8Vs9(ZEo4q^*&r`2eF+x^nnnTL_o`@0w(<Z^2g2$ZY{yPqo$n_3)o=x2bk1LDsc(cu{4Yy_'
        b'`QRpIbc@&4ytSZ*2iob81oZpwZ6$f1VTfA-Kz3HJ5-Dt?Mz~)f|mhIXqS<B`jL4c1WpE9dN+?~TiMIY_fECrBa3h#8Oyqp>e'
        b'ZlzsYBr4ZpICBn)q%(n(;)9K0`@{Bt=1T@awfVxOz-!$^2F}rt2ok0@Xp3!)mWM13%|GR&FS_(Y7C}?V{C*=h0?do^)V{9A*'
        b'ao4lOJP`z%>`TztYaOZKpr|73MKobeZ64U&MoOU(DqvPYpT9H3%qi%R^D*Iz8`@@b$k1nc!w_ffhy56g44Gxcrd1|ORw$cDm'
        b'%uBP^RZJqOx54bj5JM{kgF7rVuf9I977CC^=d&kOKM2KYG!GJ()(}rhS!W_kXxNBfv<L>AKrHZ&)*|>57-XW(T&v3uF8Tp+L'
        b'J7H9P+YtZfKJ!y-mMK4=NekTF6@ig|jg<DU8-3b4As)iAbHnhd`!{q*}y=D)@ai+}EQKCwwkSPFEi$(%DO3uXj;oI{m?jg~v'
        b'$@uTJT`yOVwNW*7Avqt6q>X#7ctXjtxb0+>X;h$7Ikh;!f)7vN37}<%XzK`vf4UJ&H%+;{<syVyjUJ4fH+S{E|a4MpN3<(Fv'
        b'oNk+|R~n;%=JOpjkGoWz6xc}8BcMKGYeLjQBU&vq8aXw1lKO-rT>fsW3=nv_Up&<|<jUXDblDQ8TYPKc{<gvVJ1_Lw(wUMXS'
        b'uwOI*I~HxARekuXpJd##ONcdJm7j-+uWk=OaZWcTr2ote|`Ka3`8X%9vS){EGWsVf7FYkR(Xo+(^0T$9k8(-*GbCrCSi?}9g'
        b'iHtMKf!zX&hONZda_`uViRb{;+Nach?m6Z*z5K?0)kgR0cA~-$+$pG`)2RWCY56?)Tv3TKU;y+gKF^w=Um$9)cfxRZZ_x6YB'
        b'+g#kv9*oM0(6diFUVE2zygiW)gIeGr37{?}z(2@a;0!`LbbFp5<ph`(4yl@5juO>Vl~@2iG`CiluM!BzSy9I&xFO3R@bOue;'
        b'p^=wIG#o+k1d~rHce@Y&6r^cGMa$zaYixfNP6{KPHCFWT0c2sVwtA`2%ZyzBi?bBNLF!ucu@HpN1{I71M_%(t5T`Pb@@^Ri}'
        b'wO|f=o?Uc3IaE7@1DhRfO@BC6kpF*@9$cE`K7L+0;t-KimX=gP*!`uw5945va^>>W<3D7Ue*!lBD3#9ky89YH@8QAWljV_i`'
        b'2VwoU|(M2&a{o|%GX>QjOSb1_~agDu7v|S>Twi}g#tzhggcFnKHc^a2ZANzK4g49B(SDCfb(|F7sWZ+=}@9Lb*9zoj2>=Hy{'
        b'x)dxOIa@h?E)w0n6J+y83kV($Vb#7&&)d78OYSkVyb*0_~X1@gVMK76SLn{>harTY?N&pd5>PJ+E}^UxhUk2$Jg3-ML!4C02'
        b'RhqC|?}7T!CeFz@~yiDQ8V6A0Y=^ZJMF+mw1Gps~o;>bi)SU+bV0U9nqAYS8jVDo+(rqrK&LQ2-t)QELu1bgv|0%oBbYTq!t'
        b'yycxkdL+v5QM`rqDxTZ61N!P1ac|IP2;itBS%P;XV68=ejk%d2g(th2DfHl>(J*xZoz>BdkNst>=;&LY`ix#@mythqc8BvB{'
        b'EKnd*-ZX%W#T6Sqdt`8DF_L*r^AdS0BQI6XOZ<1~fr2q}gIU}V10={q-eIsROeSDx^F0}Cuedr&O95q%RvoL%FM~Cem-6OUe'
        b'@vDY9*%yO$xZF2!;@h%&8Y!RKE-0T|0NQ9PE2wT`X&is7XS62`u&V-B#bZS^c$XCvhySg01aPr!wUUoM$G-22G^$axmNH97R'
        b'Q!#rgHreP=bdgAzV1KN2BWyj8bAVg8YZIt;yiB?X{)kBv*ko;}oDt@c&xvbCZJ6@!DbPe{}4l`^Vx%#uZfvTUa{2#W+>WAXp'
        b'xFDB~Z#P+AJVX_3l}TuubxAR#Z;Za7Lx3il6T57@WUzMuc@{1f8~v1D7dM?dR!01($&srdB_(G=s07JmCD2Dal*mJ<iw8j&S'
        b'8=SXpw$M`2c6ln)UxM$SSp#64(Bm__HPs`C-Qhvkcv)L5u9NYs*AU(|>s5rm-)|#H>`<zp;<@YWE);5W(v!b4biTrD+4tvKn'
        b'URU?*I&VV|eofuYiJANIKe$f6W(1XafLzzT_&Z>EcQGukUGc^B@a6wS#{U_lUZ|SgxfV^EkHh-nA}-FMSo~K3<e7_}xixlJT'
        b'@B+~uNH#8sAQENaZTQ;R+=qC8tI~&@2y|<Pq*&<;xDp$Fj}EpAUhQm2>!rB@7u-AhbC)WBte<v&hb2zL?#R_w5Kat)0!~AvG'
        b'&4P4SCTukL{b~eiMP>{ib?K=)q`=b;FO=O-0~+1P{OlR<;7Ai`!jkvAD&loFRs#o#t36%Wis?WN=41pB}R?yz<^O*PMP&3-5'
        b'+BE*<_;N!kJ3uaqKhE-G;WXdB}~)S71FLqIowe7}+Z1RWgg(>Zj&gG&R4DctFO-PL&|WG@l4oQwLU@gmn0dKe48+N~C|oI#}'
        b'&Do?#a^mihVBetlf%gXK$0t=KS9?sTpp(nx)MvuCxU#Dv*n8HWdl@ryr)qj=~oPmQ^<)_c5y}JZ=uCID0>$g>%>i8pt>8gp4'
        b'GgiMZqA_9-4?1-^*_mq@;?b$TXZXb?h5i!n!`t#Eaj-i5N6)Qc#SI7y4{Wg3k9fC74^wOv-ue~cDaeTfkl1^ei|rsunFy;2g'
        b'3Av79?n5v#*opgNF}3c1Oo)H;Y{-R5^o`}$?OUPw^&CK1~<lLfn;(`chLd4DoSR}hhPP$9!Kod<Bau_S~U-5`%5h5c^o)I3l'
        b'wf_xHgr(paW0s)}eWmUIOJYw4|V~dvV?}wRk|dcXjUt>Gnggzv^+kw+U{R9_k4^*B06v_yiB`MqD}_H^3nQCmnp!236<Y@PR'
        b'A*t$X8dgz;iw%QG;*Up~eIDO(oKG!L7%aX=}*TWN|vC;aiy<@@pe$wM{YaI3#C7`6UfO~JKJz^k)|6u*~jKg|k^@Q;r-R$O|'
        b'4@z*0J{>is_8qNgZafy;opG-Uj=WgEmdZ@uZ3kTfJrp4W;ag~Hz$-ecC535)pOi1qgo(0v#MWC(thqxEtc{c-4B29NHEG?l5'
        b'7Q69pKR;%~MhC-r8+;b#zz#0xWaV1UTW#V=hjIS6Ko4Jir11m<QEZ4~9@~pcKykCd#z(38GO&zd$sDo%O7IzIZCCNcW44(d2'
        b'Ol4~`mxEu=MMqSOOPl>hj(q4!O-|yKBj9~+jk-$>!t0<i&3$eklDDPs#|*NC=LqEwpLq>`z7MZm$ynw+<*80Sick))|osw4@'
        b')$CV`p#g=l(Z&l-3m#%;F`lgA1J2j=jHb-dxiMoCmWbv-Um@;f9_^9v_CENXsiK+FIsE^V5$wCaipAvSyhI3rmyeVBK7ScPG'
        b'-Pw0kWe(7rbRWju`c5ainBBiW&HBsUO_smk~-z>l5cSl$B7={b_jWHkd^pU;$K8GWG=2j|3co=0CjTx5*l#lDZ!)4s{T303A'
        b'>WfNLyn}};Kulv0Y0WXc4E-}NWE`ApKFJHALtvTVyBVI<~tU*c<VDs3g(S39g0LDykMl5;gj4)v|M<Zf<a?^vbGceew#Ju9`'
        b'O*{hlQz+8L?H4$p)gi}TPQv#b7NGsm^~lo<JA~Xj7seudRUMiHl*+3sEu>*J@=QVNPOZq8CJr(tcWn9chFMG!PVrWCpMQA2g'
        b'n$WOq+yZgh3n%s0QZj93i?(907CM@!bIVj-3*W?xl^h)u<^kd9Mw1Jx!_pFO#HXDxBqF5S#6kEt4(dS?<g75ShH3e-T(0BPV'
        b'3;m(z$F#{yPtBX_g&oy1VTx26y87bN$hx93BxkkVcH$6;IE!d^d1gFZ#@B-3S(!*pk4i>l*64<=<L?Fx^>ywRrt#lUV=fyHz'
        b'8$NVVFKB${)e#nY3U1Lp7O^GTj!ZX;kCyXp>^byslB@M2nwjD<fjytr(DtObJ!Iy?!FLadf=8#vOQXePm#jYJI1f}DHNqm{t'
        b'7N+Xx3nCUAfFJfSZOr|5d$cg81nASL?w1hYoKlPFcJPP56_vyT(kC~`IxYd-L*{2u+;Is_W{O&v~fuV(`{fglA5`05}InM+t'
        b'luCEpAi!_mtP|~IC+ar*e{lcR`<FM7RUZ-&I4HWg1f2GdAVaRAUq?7DyB<LPf#-FAIjr%JjGZzZOy2uFu&CuN8PXiNLa_cAZ'
        b'bMp2PM{~RosTB&fhw?QvOSwuentaBy9hp>R*XH`Pm2-L(xM63%_(>ml8C3Zxpe4xk^lEv2VCBERklno7@?Jy=e|>4>aU%{*k'
        b'*Rp=jY>}V@-Phpt(fe=Q0O9>mCr-l*wu*nuuJW`h}|=IvAXsZ{&r*9b(6-Frs@B?ztn>GSv)jesHs!>29G40-4l5c#oTj9L2'
        b'!`wUnKSk#i12SW-lP(uzjvz?#-kz_*)&Rq*}MUL5S{Dy47u5~#hliccBrgtna_qB5}JvU>N~aC#H)57Vs(HFJs58jK`ic+(%'
        b'#LS|p-Xb^$fV(cW_BnJW7-(L*5`0h}SKc>U7%9nX^^U1t8OgZo>!<_JoE&KSe?T#DY6tS-#I?uXh*zt%&(zf4LevNf4vy~Lb'
        b'M!Fhh@P7?sAe6z|Od#mz*nd|F=BYh7@(?rOz_GJnIS=mG&>zmT`ph2PL;Uq@KiuZS(A=+vTa}nbg=@df6lsTZo@09eDsm|%X'
        b'PjRrBT&ZfSiYd;kUS3jdLqxdpI})5d9(K@7=CklM}V`Lp^YUq#G6FOVg_rSbM=YTb{A@|fH#fu!qEeGeI2mz(y^*(<@;ioUW'
        b'L_`0weaOZ1Ge1XYt_Mz!}Y^pK3U8PBgkfl0i6R6^1oVRa}w6Cv{K&SqleV&z+(pJ(}W#dzLl?)I6ipB4Jt|+~04$VjDB^gAA'
        b'W-mdb8J7XI2MQ8z-#m|N}t^vtY2wqM;?v2B0*H8>$$QxaBanY}k_B*x(2-FNi*Bw@8H|HPAjCErVz`n+W$hR3&KYjEiq4<<a'
        b'i8vp9m(eiBM&S$nH{C6Huy_fqwB}FU*-YOE<UCPj?fWu@A=j67=s#m{KB4gUp*1&<3s1uR0r`%p*W@~AwG1<L+YM(B2kNToD'
        b'vGe$TVW^Vr#bvg1iJ1jhB@Nvc+&N(c_Gi2?K6g*YhLTpIUfNqO%<4h_z%aoogiFf-RJ_$`tDc<Epxk`;j8Q<_$DBaG_@b(6_'
        b'iOsMoI3y3wknyTlMm`f3`lGF7OUj3o&2`B14dI)7~-n*q$2m3vHE7m<G`(o*vp2qM#^hyrSm=G;E?*g=TNWj6rKO4?n)fUU>'
        b'6zwbR=y#w*y<B?a2@R#tb`e%x}+XbF4!^v+*_di&vA@7GB-LF<b4B*T<lRFsr^1V~wujnx<`j{z^yJa*-V?l=97uX}=W*JOL'
        b'b>yD}>9ry6iWxi>GrF^PUI5{3o7<?r5v+LhkMcy?7NO=OdY_e0$uV|lSTKOFDqYVHC5Amp`pos%y;4o-B)>cByztg<+h)))Y'
        b'15{BCCv=U60$qOM_+m6lD=RgpgUgKoNJ_+D#knCmT)P<u2kSF`)cH*@}5nx+<CZV<Mlot%{dOaj%J-k~F)9^XKvR>G3=|Tpq'
        b'ny-?3>!|ZN9~ghpIiO@HMTD_KGpCOhN-l2~zoiO$?w4V?fUMev5eh}7CQ(qq*7H&On$CbN*Q|{?ndg>29q7Af7R|pvl3vRjS'
        b'm}|y_y+2HURJFG2K0A>JtCaTuu*0Gw}(?Uo4kR&r&yNrOS*HI0BV*oct5P^uskSu;qO>DSSt_TcQ}9MxQiEDTPQSM2A79pXW'
        b'BsRncS@E?wnna>&>`bS%e)o0_9}yPW`g4q~NfYxo4SAj(qDc*t#Ze$tGXt(IK05D1ZFhS==)Y101Dcd+OvL71e9}2u65oga9'
        b'zONqup_m5t^9tP___*R`&z)+4*%E4_=2dx9w2DF5dG8eA+QD0n&(!A7VPB0qEOg%|xH^rgA|E^+fOYmPN}-=sxKizZC92pFD'
        b'<P@<&O3ky>MhG!h_9lm9!&L@ul9`V++Pj4aH_4~Vt2@XtqELV0nU7fR}2>g7{fHcSJ$&Lfv0ad-d-E({YAwq#Vx#&A~Ti9?I'
        b'-I*q62Uetphe5E^T@)-@UBU>aj(!jGr|}p1C)%!qba1Hn;}-bcW;Dw>zpNg&wu-q2S|9SOab+dIB<1Sr%9os~5VI`8&;Il#I'
        b'hEcdQVtB_4@T$~3vwdh+&8n)-45JV@c7lK9-H2i8vh3T+^dzJ9sfcZx2E{CzT%%;<|UCpTMXl#tJ`xAL&l6OVLQfm-3ZXpIO'
        b'7|I9~E6wc@GoM?PQBsd7a%Fo@m+=T5VCyZQ8bGgjx$X&ro~1ru*?Ra8dSjzkuA#a+dIi8CNse%R&!I*t}A2zhk3?kH$~1Jqz'
        b'v(V~5IH;&fE=t4ay~AQKLU2!Vhl{s9q;aeKtx2ObU4?%nu*HEvDWaYV{=7r6AO>w^tiyF~53`m?TyoASDOIykFC8iA>?_Wij'
        b'IcO3n(9S1Xsr*m2_?$bbk@?)dWl4HDEA>YW)H}(bsDwfbWWH4xESC_3M*!&}{=~Wyp0hS&2ef(sgRiBLM$y&t$sj>^CucZmJ'
        b'Fy*0$#JeJE0Ts-H0up%8zn|O72Zzaf*S#<?s!PiV!NDbu0k`hU`$BOrF98-ev{x+e%eIDCuanZzddURewJStE1U8~u0mGEG+'
        b's+T2>%m<7Y)i3YpfrVz_wk(HB>4>u4%(<UZ|DCe<RHAJd6+Gdp>dYZ^ro%3?El_~@Ye%-hGXtuuRkI$0<sm~ZI3^h)0hg|YV'
        b'%sxCf?&4!s~az<4j5Cqke4ZISP)+KF&&UZYDvQ9Fh4=&Y_AXpo23gSjl_h7Cd4Sd7s9usF<=A48D)Mw%*Xr)-e*i%D%_&&Y2'
        b'TpwjZf^tvjJ`&<+HOC3xPey8Egk4w&&5ec$j^`4Wb<Xqnmbict5_7BGo^Jwq$rNQQFmzl{xgt1KDet4D<C-HftxL~H|Ds;&('
        b'0a2pc^`uvvs6JDd`thT0ccI;`F{GW-*6M-@NOq`(Ks048PuJp3D?Xwk@=26|7%&s#L1UDJxK0Leg@ogp;D3Hd(d+8H}gmnY1'
        b'`C@2WRJk}23cAj9oC_$eLe_M{>UQQ&!f#Q#&w_-t-TJ~^^t^l5<4FgQmC3^=e{$muV4V9gMu=M<+x+A8-Os>Bp{o)Pv+nKmD'
        b'wz9ph6BiaKe710arins-kA{j=ep+-2};vQeP;Pp@3{PP7CwLP=Ol9nK!eS+GV7QGj}zB24rU+w%*FfX9gRGuW6VInL`P{~Q#'
        b'eL)SL<z}Y^rx{;>66g&MK1k#Arngg28QYnDTgi+O&`r;|h;m&A~6zqrWqO8R2Li)8^&fVc^}b16jcba}dCwA-rpzw7VJGO47'
        b'60C1^5R><bRqI4T+L9&QJ#G)gtDOju*D+^v2bq%&Wa^@ZE<x&~C}TI$l*uW{e7synQ2V>0EW^D5qRg1~^(G!wm-SJqq-9Fm*'
        b'ZpHI@;z)yKWTU0g+R*GX(99tgBB_H}>Jp#sl9|@b;d`Srgr)suF$Yi`V2EN3bA@@Ir-Uc!Orb<KdBT*o<x9^nLul5}<jofw@'
        b'`PdvmSkp2}@T<(WFO~rostCNIyIq6td+jX*axDFM<@C$whrrs)KU(8sqSct?eKwf)rz?K=Nyc3~{C|2k^LVPd_wU>19LHYEJ'
        b'Z7HBJWplHP#IE4NGeG}%2Y(ilqhp5Lo$X8MJbUeBvVpkiYO`x849KJ$m#dHw{P6t_xE{T&wuNW{ra41@AY1vwXSPj2R104c1'
        b'rscg+qNQ>v4Rd``?4hU!<Pp%O#}ZR_3mFKOaZdSUME~(t@Pg1zt#8ru=)3!O>?fj0#t1WCSt&RO7<pAN5^7co0yw(pX0@aey'
        b'67GhpJ^I<M>nM?A>V&&m5%?nhUYn`Pz>iaOU8%e-=Yw;Q}z-y1|d$5GrFvX~_tFaASxEq>M((gdp<1T(j~k3VYtIA*Ga17fa'
        b'e1NukJd(DAldr3`caKgfS%;Xkrn&rP|E^4xvy_Il|-9L1|4c&HyIeqBT%6^Atcu}Zx^rMVu-<qLwhmCcqz$hP`*Z8h|)z}VK'
        b'&`|X_I$rR?T^!gFYx3oL_90hfMTfdgU`FNhw?hheRQF4dTh$J$wU~MkI(5kP;{l;JY~X$D0Uz@7cQ>$sr)By61Jqu_6f5b$_'
        b'#KpA#_6FM4GwkcbKg7ep47V{ec-y^X6LLFDoO%+X+vsyg~yA1f7p7^GcqElpWE|eTj2be2d=8q>MLVyV1mwYV|$R>Il`Z|GK'
        b'-FSL6bSM8x()=Pz7(MNUEJ{&-^LA3!FDJqh$qUSCre7S=DomvuuVBFdgySQ-3SJnf_1lRh-cT95UhTSdY(QU8~?U;D3t&^TO'
        b'}W8%MqK3fR7NMP4pyd1kY^3~`_)o;0<$b^7I3wyF9)bNls?+8#iDi(pC1vw~_IP$}S(&61lkW5K8ixa_FBY+FVN-dy(I5vXl'
        b'7$%t;@<S&j=mKDaTwH$j;_2Seq6JTlK{hB40Pk;y_g01sI_sGuWqLy;~SCqemF$3TE-66*9uN;VI9PN>M{&GoOI9H!h^46l6'
        b'tP2M!oR3;7m&Vbk0+uIyc&Z})2Pi5ywpSTvl6Dxd23;MbVQO^3{%HcpJTePs&^kd2S~IJj$wdZtQ2;XWbyC_IDn-lM1qBWV&'
        b'qy(QX;b`liw_E(o~3nS^X{a<HV9ZVf03A$A0NbASev=^PQ9`>G9zLd1h6;OS=SO!!nVUyRDgB+UTY@lc6xTuYh^Gr&^7pw99'
        b'@{*Z=hme?}5HH6|7`5jWR^F@5SgyCW>=_D2Xq0x3+)N#{q`T@0(6haV;Rg?vYm5h6yz<8WcyaqWL4g)DDdc;V{zD{%{l1V_^'
        b'Q={R(X_uOS{}-?J#*r+M=(Zsp+65NiMC`nIs0P&)40cJ@9UJ0on95Cx~@Q%+h`5;UW;g59*P<{L2`@Xl-L3(Ft8?L_BP$EZG'
        b'Vl0!_t&+_y3|1=w5TN_9%0e`i?)s-c56|GZVhv^>4{!ZC@1IbZh!pQY2<z?TsePk^3_i~u#faTpN{}CQ~Ambh7rS${5Q3CIl'
        b'ihMU2JnB%szJ~GoSqe;Syq?vn559(ATMqquEnc-uKj^>#=fSo1<J~^yLYP-QQ&N*Cu2J)j`Cr9G!Y&rmzw^KSCfIhA|KaX03'
        b's~#&f?2iyK_3n9oVxn0D@vq|93x2M#LJR(ttQ?QjethG@^A`?e=oNR#$l7YQ@_3JvKRkTgznq9v~bgH`n;G3U!U7vG<)Ji8W'
        b'mRY<<>7QFSB+dn3hR2Abs5?)cDv-j2;b(Q3M4p?>hmbN2hBR@5CS|NJR6dGudq95!n^t`&rBLOBOP@hiUuCjcN3FS6#)84uy'
        b'%Ge6asr7GSwxrkdr=?2qlMk|7g}pXm#J0^Z(~k1I7C4xs#}B(F5RX!CtxhDj$OSrBmbq_$Y&-3nUJ+bs81yK37FY@6+~>R0E'
        b'VB^1tKdoTU_=I;fSZ`i8>gir0OKEfm9A_gucO+H8wPaYvhkDRRb*l~iN`VY}5n|-voK6msKiZ<`Q7!~GApjweVvZoCU*37xd'
        b'l>eB$Rbcr`GDJ`OVMaNxHwDn<*cXMDwm*nREuVK*bBkDj6=C+Qm(J^)V2nmkrJ$ad6@Kbl0ef1^t?!nl0IZDOhRnwX99@y|a'
        b'7DdqQ!$p5JQki}s7xv&asSyl2Gsh(2qF-wqV*?|*T3DdzxJ`|Bn8M$4({if$(_Uh&HMf*d`i}ZkB7E9%2EG4FBC_+KOnhz=-'
        b'(R^*lL_$^Db&36w~7k2+g4*G}6QfPSnX>FJ-VPFZmC?m;J@I!>2=i7@&4?FT>WpuY0pnY-pYg@#HI)=K+|GEwyk%)s`=S^51'
        b'(rD&oI!L+xz;AnJUaWzdp)fFBcDi!9?p(?MJ?3-}>+DfvhFx*i;MDm*Rf(x3TU73ThHW>Ff?59wkt;v#<}?+=rky-8-8V_1Q'
        b'R{BxL5(>VLl^6+gN{<J)vU1aZkxz)-NLD2#m;WgU|cKq`Y(f9_@Cn7z^WLBj46R<bclv14EjurGJh!*ii#H?HVxwNxCI)d90'
        b'QK5YG%dzW}cvqYe1;NAoYd)<p$IwEP8u$F!+TB(NsLPBZ8kqN46M)TYjUe`CN48-m7<ICqIcr=$PKzO#PAiT|&%%NtA2iFxT'
        b'^9cISd|mwe8c;uJm}sXO#wwOS__=0T3!;+u7tZj#RZN;j49V`lY#E6io)ROrXJt#jFye~6>U_^qs!f?K}8(H-g%`P5reLs#%'
        b'6zT<;&&6)|5I-5TXg`HJ>Ybxnt0#TUNbFkFyt3*evQ{#pBu^qk&ynO4h!ur>Mw5eu2d`dLyDA4hSw(#dc~iTcOzQpubw)Hs~'
        b'aAN3gn`AfS9ws@ETFF-XC*>csxfW9Xymi)|+#>68Ngou03(l(Jb?mP04qmD%ItwA0bVAPa>y)w97Xse#6?G%uRQ?$_c`SGGb'
        b'6MH4-FicNjVEimpprod^s#jsu_^>kzyaKDvtKSF(-4-V6}^jC%R`v7g)D}FpB0wm(cuZ%qzQ^f)3b7hZ<XtEFj=KASgd>?<m'
        b'fJ6CGGMy;xO~k?b<Dnyu@0(IgttdBYH=iQ+A(tEh_e;Jg$(Z#&^}?hf>517)$u_(m2x{2<)sW%#EjE<w@V=QC<tNE2su^#*S'
        b'?0X8QxpM;C2#X5-ugYpX04wdnYj0Fyz(9bzk>JGyNNf2qd^$i)ORucz*p2O>fO@Po88HJMiHP+3k+*q-=1Jwak`}VTd2O)^v'
        b'-~HTRuIeRWY+5tUUV`*~6)0HshyFf&F_u@%f1jvtY#u+t1dP@7h3~sRt4+Rv-JIRyoEGd;*6)l;BNzFnVzE70$=H=J93)1l<'
        b'~P-zzg#hHAz577A|c_&O}21Y&&iUl*}l&?l}OA6-h|jvl>$hwD(`lR1=iN-_eNp0tsGp_a&rH${MDjl|CS3|?a@RQokvuS`a'
        b'g3Gf@8e|lwpWDvoK#Y~IEAB_<`APr1}<_iX!a*s)ZybMjAqUVvJIKXu)WlQ(`**FwfKC-o*x=gExz$Wp#jB<PhbGwn1CIjvH'
        b'-rlhgX<!76ne{xK7XpjK5Rez7)7aYcQ}C}l@rIP|nMvweX8^~U1hb~=it`jGr`j%Z!Sx3WFlwL9ntXCR?BWg%WOy}xDlA<i1'
        b'hP2Clyd1#UuDLKb+JwE&>uz?PlsYp&DO{s@*~H@wyEUa7W%Lq2pt%w3Xn15V@|L^$sW-N-(U@*!f>~B<Hiym)Naih(5_qa<e'
        b'Ia8Bn~yXL*uXH)46j+?1WFgpv~p<Geyt~E_(`iJX#r7#N>ODZ>X!~dUF)b38S4Jcc0}1dA=5c!EuLFA!Z`{nNLg{r1shk(NV'
        b'JO?5U^n`IuQ9E+3-^?A75zM~(^TM0LjqgQ85C_9~*Q6g9Zi^x;K0=WquWk<d3iL-7lW95~cZQ8RwxdKzv;;>s92Wo!4YNu!K'
        b'8T#@1j)VmU|ki(_%)qvdM<1l7SF-d<|I&c)fG_2ke6TSvV8N2uZwe!CB<|dTz=Q#3{>5Y2^Fm~|?TG_WR73i0SRm>DUf&^d}'
        b'zJvLG)=(h|MwCDDDCU9no0qh@okDA>NU~E0=mcIP%VY&h*D{_ywug&`NRr)lPW_AyFz=L7&LkI{+DwX3$-3z(517fGL&x|<w'
        b'D&G)U2Q7sidoF~7l(zXE<F?hji*JbnrY^E0i;+bCywJjMys@V5O{3I-%2>jFiBV%CMYx4crIqsMlUyQ=R?h};wWPlhy8Ch;`'
        b'ta5&~hEzn<_k0gTSloRqKpwM9<z|Oj{No;5i}maTJWtC-ED(?N-DuNujLU91en|Vf}jViAMw=byr2j_4@Zx?q#AwK`d^0DLu'
        b'{PP+NprWr((C=M&^FQF!T?5*;H=ZSW;6l2p}(0C8&44-`)O3!fmx8av&qj4YE)nDfuJBtE;@2HyJG2hf~4Z*mwDsvS?a=URi'
        b'a{iF||C(?Fqg!BQrltnd|P!KAuS~VXbLrt|zGfk3=Dff-ihz!Vm(8AOrc;1KUzvrcM?<JF4+A)n>v@7#MdbmhLb&m-`Qcl+S'
        b's-*@>G_#nP5IH`d#gT9Td5e_24^|gkoTuBMcjyI<5yK1IviakHq{;PceFOsxX}In9Df3|X)zF=FswU^nNdz=b7F|@U8UIQHa'
        b'tG-UV@L6LE>IZ#ks&3VSx1{BYS$+q!?QHh+<X6>CoM^-?W2h9v8Ca?52xSlq6H4!$<I#>n|ntueFIyQi^T&7z|*B|RUq><i2'
        b'7~C#Ig$3;lP~_DlfWc8RWhHnl5yNoIK)y$av_#!WFh|PvOg2v;JZ@E3h*yyO1xv)rb$vz$||w{v*X04vVW<nhvxMY&qeB$AA'
        b'S*x5N%?Kc)U;hyz~q^~^gW6OpV<1o7@_JzB)KoDCS!$@kN1DrALxDIlw5>D9Yg<*(j;#?sp3;JDTx$wDx9`N|5CIX{+kOxTG'
        b'6)b1_I(}}PSc!3cWwmd+&QCeYWHClg0I<4xer?*U#p~h}&vTJ!dJM8*8u1i}-``Hg!hN~;_ij@TmO}-HFXIz14^j(pXS?+Jt'
        b'|A1EEcP?Y+sop-hM)(H?_n#Dyfc-hV`EBwHJ2fzFEZh+IF66``pz*`)(mJXgn)E<y6N|{uU4J%uP)8KJCw0qc&XM$LS}N7g#'
        b'c?Da^(!_^T0)V_(qrqwVx*7!dbKR77{*`WZqd=*y_g9U;iNo2>{~;SAqCL=!R-P&>D5|-k2m5-!kU$83u}I@o{MEgv(Bi4-x'
        b'trOQEKZYS$B%slxKL#1y{43)0g+X;FCw7F3XO-GY&)hDUl^H51dI&BRd?J;bG06es8oNg>6H-A{^e|EaO6dt;9=>CH+fk?*;'
        b'1bH<RMk?<i(Bpj{SkFS8~WRg>U#T3EF?k87H{PGAQG`1un|wp+w=NeeLg<xp7^NjB4`sk@6LTig;HNL(7O--HwFrNhcX|G*7'
        b'z^%<VK9>OohyB9aqUrGUZ48QMM8&`@l!g1cVFms!PFV4gz%y{&Yys1zUk_or+pKqjH8nP-$<3H0tRhxI*1u+EzTNV*me0Xn{'
        b'tm$S=Fv+d4@d(o~7iKVCVQzTW?f5|)T6E#Fg@d&7+%i$&u-2KJP?HZ~zZR$eC!0+)peq{H-*oxAD#U8)-4dJ|u|(S{0R8Osf'
        b'Oz$koC|<eEK{Bl6%lCvEz<f27a#rLhb6_=>zay>1lChPYpd$2boDkGGi;>Lo7N`0c4NCWz=2&4w^Ryy_5+PYS;iNP(|PPlke'
        b'?&infd5$+Z&4sRN;8Xq}<0Rr2VPu$+76;1mH@;;-a<b$2c}pc+;)8CttDVV*X+pI+WPw9I8A;1?`VY8f=yOG5&=O3+>M-YPd'
        b'=@UWH<y1wE*pnV3ey{s*9JUn@hKN+w6hze09Nt8AS$+K2+2S)vrVsr8R#Xi<_D<KW|1_GQp6t;PcBnIrT|%az*UJ(q_dH0HZ'
        b'ra&Vx5zmEIQ(82+?wzt%{h`1_>B{i3$87G{G7;1%GKXL8exaBDyf}s|~Z{g8Xy}kLN@+!~*8=<S0{n+}#v@py<ZO7KaEv-5a'
        b'r^&&=Z{*vl^+U*T|A1MAC*S&MFMf-QT|6H9-D{<IXU<>_1sZ-BM!4|RyNH5$0kIQr-VLiT!(JC!WZT5%#3AM1WcBO-l`=J!T'
        b'I-XM#}k=Lb|`~U6F<IF>u9?H9Cc>g$Clx7p$>t7^^hK;#8sbePH6sEP2;)P!*gqJt8r`Qt09t`%B;4Z91?>z(P#Ou**~^yh4'
        b'mV+#ALfjJE%gIde=8@hCc?1@qo^Nx8=}&>1YHi3t|^#87Kqn6#?&geFC>7%M=bw{;)HT9OQ~~#c~TMceozjQe%G?fp?V1-cM'
        b'|vy7^IPncYr&JoB=(kQk2;V8Cm$QBK|ZHKoWZc8g^U(1&?d?Q;IqAq3j9sGD<xy*zdQ%r3@oVJ}b7E#+f|<5!T?*zL+}ALQg'
        b'@^!tp!-iwu4mmkn1h~Pj+q-bS#%O-OZ47y-pI3eL!2w>&-+cohUy8or&{wDm(ak*9NKjlzV+pqw+H<#5cZe6G0_%pmf&LTOV'
        b'i_K&+CwArr$h)^cFVtmn0+4B<EVsRm{=sboXhm^PG#tu$N&XMu6)tVRX?2ULff~HLV<WkSLwy%L#BnLc(y$$|s6arjYsJ3gH'
        b'Fu8Eg6zP&YO{CvN}Xk*X#)D29~-Gj7*B&R7Mg3-g<mKTa6j)tvyG<-<54WQGevRxZXYE&Q3AUFZChgD&MV`PrZSu1nv1Au6n'
        b'<rJq1;2_)3|My9!wyBANH%WA2m_qgdw4a$%105p3)HDBNrpG6Z-poui!vNDw{dIME@xHYUhL%E%$Hd>%XvF>{$Wpj_1mEXno'
        b'GUr8-FbqwNBbhbP)P?#x>lV_jF5oD<|o4i_v^ew{&C)%<CoMI?S%#2eMpy{AwfIs*jSi6K>A7G!4Vi7T@U!oHQ&9c?SVrt|O'
        b'6g>N#}e?&r)J$cE2w*X~zx=RConU#Sa%RNZLgq1f77TwScUUB~Q?+U!IJiJX)JPd6jbL0T-3EQXjsq@pfz}$`@_tNV62Lj6&'
        b'D?+^Ahslca@M6yjP~`lBGe(>BSg7!*@w;Sp8RxSCAYQ=7g9?8%y&YH!q3O|kt2wp7kaOpoxq?S{{bic1qWT55C2JG-eyxjyN'
        b'_KBNut@c)d@fsP$%kEI^~PDxRniMRs;Iz0&jTLno~JYLz<tu<Gd}%3KP|9yqfIwIDmirugDvKuP&dda<|DNK2Q&8FiPOUd;s'
        b'HCK3c+zH87aBblH@0;NYnGc$WKR*gqgn3{8v-_Qhwj?V=gOwX{s`^f}ZIjBwDr{DOWLqJNw&n3>XsxC6Sd6?j+r{c|(waG+Y'
        b'x@`Ko<MY-g$2YYA%1xgD#^VZ!5$xIS#j!2fn^-%`R;_v=V|Gh-6R0-TONp^q}2Z(~`~5+y$Pp+gRe44uzy-^uvB52FesM?Zd'
        b'4Og|h>j>$6tE1dGId3NPJ9;iHiS?T@eiM#`eTb|I<w>XzH9rrwWx0t#vrJ0b)I25ZXPVjOLXlOv(Nt*lUvm{iO+&ei^D@<qU'
        b'yYt)(i|FJBPY&On(4Kn(P?E>q8!S|TFpIKtn?C(c34-L(qp5p0?5!j&%QMYlA9L(^z`1Zj6^K|S)jv~U{y>S5r7*Z->l1m-o'
        b'J5lQA)*Z_dDC0ltP(-KiYPFbdStH5*nZ&wj8-{LV80NjGC{<~TIc*wm9oj|%@J6i+cCAak3Q52#U`4Z972lWLAy(I=$6UuJ*'
        b'|$bNsXYV1H=fQ`G?UBsn}2f&8=?`cjYA=3Ux=ldRU%KJG~}t2VMKKkM75VBiVvSjrsN_a4r+wzPogb#f+m=0gMf$yy{A8*=;'
        b'}zMbw|3zcu*vYcqZoUTxHf8)V-IS$nc$xvFC6q-X={BNgF)$t$>UboQ+FSAHKqECi#;r-RNLN9@6ahKo!A#>zFq%qzo63U-_'
        b'1+py~h2G^yBUzA^B*Fv$fC6|gdlf&K5i$jK%5igY_ak^-#-|8Z&^tXx({tdCwHx30lMVd0BSYjW<PWTxX`$}_S=d0yi!yc1;'
        b'IXj71VwZ+hllwoTfJVK~x~0%bi+0(3ZLGQf{N7G!#|SuZC`~zb!12m1I;^S+-$t217LFnUBpdGU5HyUfKaTq|vM`Lk(lGadk'
        b'$fTo*6$Ynv5T><i3qFDIq!3cDIVn#hxf-5jPu9I8~{nIK3zzc9AKIKOBZB!&u;-&!V1<?Bt^#_vKD*^#42l4#l#pc;xUmfN^'
        b'UuK<E--(1L3#Q$P%!ttuDEYgM?IVIxPht+ETG=f}&}R>E9SEuxqf&3iNuxCIpBc%69h}ljjt%xCZaSIgMFgKw}v&xPlFtz3x'
        b'=ua?SoQ!6)m^&<CDvy3Q-RD=0m3ircGIUfU6f+9$JwbAJv^{CBt>_s(*7>^egxLk>1k)Nu;Fe<Xhv#)}7+nI&Gc;KYMtam3J'
        b'`>o?pOz*oykTy$8i5b|$e{Zc5!{YB2og$9S-SNrC!f92FcsD|Ge#Wi{U2tBg0yD}Lw;2A9PYUx&H6*h*FUAnR7!xM+)h1`l@'
        b'etH}B5jtA%qOwMW^|*blB35;8QHP>iclOq>e`l}#iSO<fhbulJzzrE+vc|6YT$?4w$f9K(icIgnXH~93>S#iX=4sWj!|uyt?'
        b'Wz@ap4zaxP8_nZDXG%w+Hh%-FT<6He6~xxU*L`aGPbH`_DWv;C;m(;%+SD%-AY_vvzY+T;$-6z%MNHhA_AWxG`Wsm{uLb-SI'
        b'CR&IeKWQwvds4<@M`z+J_BNYc-YNsFLr?tj}HKOl(j^KPy2{byHp}__M!GJ)bHInf|($4Zq5H;3ZFJYF?plb|~(T=YfA`u`?'
        b'y|^8%59C)l90L%T=f+0^H$p8wYt3sav-bg-5WpD;u)9t#1V?Nx8vaie?$i`WA$uB-2E?)W6K3b+{CdbXkGdgJCRiwMpQChTT'
        b'3OVeN_0QZXClWKMsySTBUUmtz1Zu^np&;IYY{etu3J0ux%n+lG4xEwnldAv`QfR#0En`zhgc}PL{v&Eiy&1%#pkQ+?|>)ggK'
        b'H3{APKm{&v9@<!!%zj<~OKqrx4O5+L=ZzR-Ws?P6$V=p+5uXTQ8MV(Ra+)$;QJo280v1m5Rf#1JZ@ZCZON-^KWCV!Y$`VE=V'
        b'Y1WoZ&R-y&#AZ&Fzz$6f2MM4rOj`N*L-8N*sq(HgHa!TY$OdWo?peS`_H_~=q?=m-@J>YOQn_hd6tha2L~*rH}-||`g?mU$;'
        b'zL%e^&NuOBfIH>!u(vOWTWbqsZS@yOwnSv#9-_B?E9-H1~1nH+6|I%yr4%Rt#2@{Z%knS~vJZ1y^A59`&^C=mXu8_}^0d)}y'
        b'&%7umu64G;X!b;jyZ0?9MSU3cSXx*e7-Iw;xgmF8`rt8#ZB?v#3!KLS_=HaF?2CwEbRZ?}tmx84(dA+}6ZZ)4?+GS@8^JQzt'
        b'-TqHA*;{c!S70O1|77S6t^b-jqHHl3%5hyxwN2KuVzBxW1{ro`dc{Q6|8=!#xgPd{SCUQ>Q-%DMS@4AY9tpzf|sE#6#@dBHy'
        b't-ifNmO{PRvX>z63ebf)n+c_i;3T1`O`6xW2ZXgUC}`9u9?PgI4_sa`@jQ%oTd03OvT1QQ|4Hrh)Z%N<(<X`Wix_##K5{tbb'
        b'~3MOJjFB%fdg%$yS|4gatq)9L(bF_fjj&uIT&b3!-lI#@h3n)TEVLihu8Qh0?u`NC+FT)J)wZ-7Pc<P*<`Us@nPr6g6J&O_1'
        b'dQahhUfm8GT&oKBA197t<TRT?gA8t&VQPgGPeBmu>Z728LCL#mEBAkqa*}$(==x{{KLh1gf$WT@>{nnFXPhx!n9WD}(+>EIQ'
        b'+^e9I??fpHaHNjB>u{Y0M{u4mb9810re9W9O}wkYhH%S4>hwo?H1l%M#<lx}N!odQg4Fdb_i4PpDe#D%$*{)OzBpe*8J=;HZ'
        b'+bmRAQ<Ad)+kg?wLdi8weI~))+sEYCBnA#$ZzV#jTZ?2%E1`6?8RB!{6KGv)7+Aab|d^eu!xPsvonqE~a!MTTCxXBJ?U?1Bx'
        b'^Ikm!t`Tw;=jb(QNmv#rD0&~gE3$+zy!|g;!R)d6{;~!$l#+5ubm2?``{FCPCQ0UBGOO$BTmwZz=B>><oOf-fzygaVl`+XC?'
        b'=zhv{MlxIyNmn3@mcUCjWHwAQ0C@2sPO(7E4hZbGaCZUW7_s*Nzc-d;eew}#HgaGa?Byn3tse`6C026{WG#a+1^+n*5SE@6c'
        b'B$dzR;n`!L}BVol?;3d^M>c4x=2!XsAVQO1R?x4X-drKG$}G#l}+u4DkIztn28Zz6)$PY+)<4toi#6j+67Fc=)#aTpoNLTvC'
        b'qz2h2`0)ZM=s)KeUc2cqS&6$eJWt^vpew=;1xRrG8}pcu!Ao@}Z@!6|ZJP;1+5%RfEe`wx(fu%@tiv`tQJF&eWg{X2zo#7Y('
        b'oJN?#PudaY(6wo#xtdrju%82k}z=<&PIzoLY_dl>%*|?3}TgNLHsjxP?8KKeR)nNBM0~_RoGZwnUcs3z$r@{q^Mtuz*6#2b`'
        b'oIp_!!;azB^x4>Vt;_dm0emkJ?R?{%(94YoPz#L9_Vm-Mqy)bG5ps_m1@v%me7&H1DCL-I2_EaRxp!h+J`6nfCSsU{Hur*mC'
        b'}%vqLrZ|%beD(n?WcAjcnq>Y<1(WX-AtOPDwf!=ED7r;$_>_`L@co?`~&I%EH6_Okkx$le&V>NWM0Kl{D14Sfb9i&g5ZnDYc'
        b'5z>x-Z=MTTVY}EBNnBcD03j)}K(J7jQtvl^kQUyFLWu+@;E(1VQ=CC66Uj$qB0fYu&WXYW{n&)d?cjWJ}hbZPmR&h~*~0O<%'
        b'#KsF$PlL<FW}URG(VdvxMHEgUI2V|}XY+MYDxD#Xf4c$#b(Mz27u$p$5va_pg4BZ9!;X*2HT4Ii_q=zy25!n^Y`T3?_1nOG='
        b'wzU9597pGDVITqPsqlGI<T)NNAV7}DaP8|w+ws{16pU~qP5W1bs{AXfo67p3#-MsCH%bYf~-r*4q6aBH1MBvEX5?rQypvY_4'
        b'T|%BP<IW74tj=z7lGF0Z7-``!N!YT2zmU}Sr1zyAXw)iYS(5TW9*TD6->wpNG9J3Ci~QD4vDz&Ksbj3V_C$L$!T<VAlG^mX0'
        b'*z?c{Po^<C9l~tYpB5<S|5TEuXN@X(ofK(s%o(V6|d38tT3+<I`GuYvuu(nRY@L(F;u_Z`c15!o{NN#houG|VYSRvR^e4z*Z'
        b'iZ>76e>2iuvfd{p(j5QfhII1@xitRr+q@^%BJwgnda<@j8{8Na7KVD$LN~SVb4Lr{7+g9<D@yN{>7w!+nNE1Q3iY=(Lq0wDQ'
        b')BN5IB5M(Y%hYa>HKaF|*xLzL#x?i`xclB*A?ic_CI=e!UDPcv>6e+_6Uj>iW3h|THKE}bF|vtQiw$=9(E!QwA$>N`?JpMz0'
        b'_4#PQ9^au516Y=m{^{4X=yCxsXqhR)cH@WmluQ;~9y@UEYZhoI#5;#K#h3WT`n>*Pc|4+aHy*Ek{cWgfh3BcKOJTnBh@B@eC'
        b'hAB6jzW=2>&VvbC(Z6=qJKr=I#`MFULsxiDz2j@&%@26DMc&}Q`Y7B8I%LpjnN#^C9FYAjecz6Il4c5v)}1(RTEr{jjRL|kx'
        b'1HTi(&_N8?EUXQ!-`dX5)9H+gwlO>r;>ivofIjk%kda=fmJ`8F!xhnKfH_uJ@4GklkYleX#jtgSwtsu+am&2bdv(bbiqld<m'
        b'#2V1?$&~h85MqW9YKwK=_te%AuBRvw;~(pr0?g+8>)J$ASyDZ^p9(Z&tiw!GpQ=2NLROJH~=<q#z*o_{(W{>cE+jWwL{wiP0'
        b'N)<z$FBkZ2Z{^j)AUPz0-LZgx#M^wH7diFgdSqy(NKCfSg7wbk3ePMdo>bA-Z)9OS)!Ad)UFB1elw7xX?prYD_MnOF8_azSl'
        b'BM|IfDShDsib^UTGmydqKlACf+47Q-Wv`(45zD$?=U)r7aCyD|08-_o2Vz4EJp8j2C@+z_@9CcDc_02dd*6%(XW{Ie|aUhx!'
        b'WcUYeotmayd>zYfp;rboJg3rs?y`9yBPHSc4~H!NY#w1O$ou2Z*0|Q$nbDr>vwVxba@eWXiARdvj&^C-Xl+^=rvzj~YS5Wfu'
        b'k~86uj5DH`wXE+GYA;(3H+fS|CN;)e35ETo-;3f@$>ZSG$i9|Z_t4*{TAUc<)J(G3`nYSH(%J{Nvghbtb6!L5!7wa`q^-27N'
        b'5XNao2*H90kUu`Cm8!JHsR}(So`o4$VH9&8%~vaF4AQ6+GRf0PI|PDUJy=g;D){Fn)S6l!KZ8$Mr{MBgUkSJqYkwXt;&Fe#7'
        b'G*{Lp{Iw0mA5uj*$%-(moXsnhqp=wSX+#jgn;9kyR*1Qd0+R)<O9qcq^B)=h@Yu_9>PQ^x&Xm`4N<Aba)Klh4P@hkA*qdEEM'
        b'R&Bg%Yl2AC8@8Bbn=BuO6O^dm~a3a^6$_l9&il49dY3m>(;pbZXOB5Tb6vN#_;YU6D<N>N#X*hh`k<NjndM{3Ts~8wCTcgVD'
        b'_1Vr8&ZWl)ZR3>o_eY?zPM7ZZmkK361pdfrR#i?QaP}Y=RWOi$XJXvzwLc9|JH5;0-2C91pe0fLOXM9EluN@esd^60i(A`JV'
        b'H3wl%7?o|V3%Lp8ln5hnh1KIi^v#ry6l6iu=3lq{wFNUrd7=F39I^}TMMpuFzLv7<FhT}2tQVM6<((NvPzy?@l}Z6fSp%P16'
        b'|?OPAb5f$y7dW3-oZ{Op2p)^}Z?fJ0OYjOT(^?_2m)2i5A!=PHB*n#+Mx5XH6k!glJk?llQ@97!q-iw_=xjkt_YOV5>5do1W'
        b'1!OY#taZZBsd@yg4~x?r=_#6-YmJ4Je!7R`8KpWKYcm!HdfQPr{1;2F!(i`#1Gue(YD!igaA(GtM=^x|R8t*lBs2qeB4^Uml'
        b'7N$PlT>B?m$x_moBW^gtE-_9s9w^Q>c8K0t#Pk$VRzD;q3swdxd7B6O6Y+D&-PA9q}7+QhV;n<BiiiafaRwfIO<?2>62%GeC'
        b'16x_M0Pi!omqMYlJ$QTJ-0f5j+$y+|D|A0G+VCy+{3^IQ$uI1CvrcM{H#x}qe$7T+^Coo&yv<aWE6Mk9upYtSN(%L@C;u~g7'
        b'|HQcqjWl@`3Bn`R{=1#l()|;V!X5T{ml9l&IvnG0)lb$hT$e7Lw4X<**TX?v=E?znm)`%a}i(Ft|D-fsIhR%tMcJTE}((y_)'
        b'#qua_A6-0H{s$x4zFsA-L#xm7(4)Y=Y7jYjCT0+ik90mJ6R7?~;Sd^Cz~Y#4^4s2T6%v>aJ)i`}=@LHLcR0-4l5Eu&APXBGD'
        b'|f4?~(^yzU9=%%0(-Ap~P=!2C*2ou1d#{h`o~f0N5m^2tzDGvJn$_eez{WFBk6OU#e?BZ3}+;Av~ZrhOJw=In5tpMdl3ui~#'
        b'_sen1hg;%dKVu>`s;h-<;{lcf-X1@aA$VU}%P^58-ZGxrsI35SU*{gokdaWuOL9*MH7auNov(!OWw}sutk(LLJ@qri<fmi*V'
        b'z9P3NUB9{7em`j{VvOK^Efqcg+pGv_JZjtsu99BH37XPJlLJpm$2k*|_aB2HgY)Bhp``BMIRqSWN8fTy@X$#E%~vgYeli!uH'
        b'iHXqMXnXFWHM7h%I(rqyQ_>he^msy;sDtc)N>n2()O7*cRV@iQ=Ji3yuBI5yla~ZIcDi~i;nay-bRP+I1H55Sk-EHq=i=k+t'
        b'Q|m-nI+?NGsKLm%-26V=2@r8ZMz2=<6>`Pd|1#;TviFy^i)uR3!(*^Z6c<ICPc;4unsA==??|6@x&y*^u{q9>r!^Y7&W8n!V'
        b'J4?Zs)Gl(d|q;OG0B?XG-a9>V?$>+a!APd33qmgo_R^37#GIN;sB2k}wY=AKU@K)ZWi+w8S0M=8*7=Th)F_DN$iID1xI_o43'
        b'jCJz*}_dA}+vF$0<S%P}Er}f*A_9fBu$`8(WHj!3f?ZtQ2?68-D&-i13cd8iy+}1v{^KER$?WarY;|XVy2^j;30YRq=W3wKF'
        b'z$o`uYDv-fkDn2eYRm93(=V`qbMR@+#>Vz$K`2vsrfl?*QN`l9ImnE$%QeWyPX-0o3~J=o?c8~t64V+t?v*+>5v~NIaNgE8!'
        b's2_U5K!_YR_UZ~cnAea)cbBUgC3AM<>_?nOR&d#=pLT*cE98v@Ky%c_~9<|TZYouf+x)Rthb)i?8X6WH;<wPU;iKUpyEryb^'
        b'WeO?*d35QOOAUDB-ZMg4apkv*{(*ww42KiUPg<vMvJ(>;ll@F^!mRd6MBtxwJqW-$!YzMNrOzw?iUg?X6+urF%P`Hkw6gu&z'
        b'QX^t8I#<slSx;Ua>Og>)gq&2ydROnwNEwHcr?55~9gqiS}2d#V%Dl;Kq252=^93yw1!fG#TBE<@-@1=Y%^f^`9TM9+-y`zBE'
        b'7s_UNW0yioq1RA={!&{7D=sr3iP~FjH`$75(0`fLCJ1+QvYDzF?_HpAArL_@DAGa2F^iyjZ4p#2o|Fj}ID5wh$wzysE@EY9q'
        b'j0v3bclg$LVu#!r@FCB8M*CFN6wP0hlGr3}VN~ZpKvxli)V^xw&SjL^1-xI==<58u29MHnrl0az`;{8{rN0jM*<AJB5CxV2#'
        b'l~X~zYlN#^D*6LxSB7|@ucZCx7@HR0!XbrP0g^*cL)Mry^eI6s~_*a#Ugsoc0c+$tFqOW9gHXlp*m-+cV&X>(#fUN9)9GSQ0'
        b'3TNrQq2b-f9H3%5mLd^!+<87SN@AfyprKGe0R{ah$+5OL$}VXp80O<CA&>SSF;~ZXKB|yN`h39+oo&#BxvOh#4M-MT&w`N@E'
        b'eX7t^X?St)P9qHV!1NN1Ycglqx>Of}wb|EW>y+<qJ&crvzuetKaDZRwgQjtAE^+`@x?b-D6&DiK@&?#k^M*d~sobl_H_lyV8'
        b'EyJgH9DHe~o;y2|lZcDPH#&YU?{_2a`z)bDMnaDQPn07f7OAAIl_D0E#e|x9_9Zo$~f78rBWrkugr5sP#bnuyuc!@GK0`Al5'
        b'6o|PU@KXSR?VAto4mgY2VayK>XqZWG2)VeUynu&IIqM+Rtgjx{{jg^m461->I<o!f-5~O1!Aid7x@FdS?U^RLqs^#%KkA7=M'
        b'I?~fyqV?{U2q%)kklC7b5Nz&krxnXL>7+KiYea2l8SLu$~qI#BCjr11m4|iN<ez8tZfkJ;<DlNiI%P}+i<I}YTi`(@%ve6pL'
        b'G~k(RLQ8nPPm-9nhd`Y*l;VYr7u^kWe_*On)E811<|(*ZNUA6W|O}-3!jw^zG|hDlq&nstlqhx$4a2<NRUX(TLZCFUMF@0ft'
        b'pjEcD&j?tuHjN<cogzRXaaS}htBG+ZN3y=1YT7f{m1^mSQWmpBNI<j&r-{;<_vhlpVn=n9_n={5J)ZNsA4d?QH1Ud=9u0tdp'
        b'$?+;Chr$4X<beyGH0&Ln6bbw{#>p6U}F%ba{f@FKmH*9bd!B{DVQ&gQ=g!1m^;T>?dhQ*n&v8Ey7;-)k~HAlf2w&@dswLPH1'
        b'N!I>kRNxWCs%{!o^BH}5e*>QvxGu?e@|L%DDh1f2C7R^d-Mwf*S4xC~XNmX1!r+*gT<VB|4eLA=ph$f9c~_HKI^U}M{=|v7y'
        b'ZAC1vPL{~9<<WdBlbsLTV~RW8$mBmHei=T1u4VrXByuGqDR}h7furI_JF>~V=Wn(TM!;t6y_jlz&%1g#)kFMsD7c-&-YPP7~'
        b'#Q5y568|w)@P)G2kzIf6u|QyNuGAN(Qmyg9_ck4DJTm#UuQRkiyQ7m!k_(o}Z~jz(oAc^;vng)8xSR%BX2-X!T|UL{Sdpd>F'
        b'sxcmya($n-cDWu?(B+x6cbD!K5Ze6D;q0&2DTpKx&VUcrN68%}$#;wv@u;4J$ynHxT|UIgHIFEilg`l)nHuqTt1RahdE%N)b'
        b'#ANPC^@&1{?nWUZo!Jn`Hspa{PpFOji9`4bOdoq=1jyautn(+ebwsCZFuVSd>_xpVK-XD(BB|^QK^amH$s8b)r!P^^na_dv('
        b'E6(Dv2Z{exg+*%*#l`V&(Nrg28B`c0rJU4Mz^g+4YbRZ3klh^tWOf#4z-hHyBB<Q?thSP`{0{eTXIb0O`zl6ISEZ**C~fNyB'
        b'w!EScAmFGwDP?K<Ph+E9T!h>aZ4KoG&Z&mBD=|Fok#@r6IbmFBbDWGSXC0KaV(-yq~U1QHO20g3ktw^!o67S$+#;KDp_s5!R'
        b'vZJqK6483K9+7jPB_e@k0l8-S$g!rCRCizZSq|uU+K`^mXz(I!k}fn1aMoT)K#QCOt{_HE)KQ2KE~`vjx(BrAbIsf(~`TGyA'
        b'_jETks@eQxVphfU7Eo+HV!mpWMwBhX-|TOM3E(TS2yrndHZ_>%+_ZuNX6=B~K(xjxbCrm?9cVsj+O@j8_!%AHwimbf%`{V&e'
        b'?=5j4P993i<*~t&znzoX~PIAtkT}$$)!)y}e8%azAzg<s52`oGN3BDO?Tf@Oe=IX&c%2&>b!s-m=u=f53?eRF^%}iakr-;Vp'
        b'1h70Qp)5K}=b%oaVCGy`k~6$x8vY<TGS9c=*JeymwbE1p_QPO*=-mskg5c995oemhTs%7*m@Uf_*Uz<_#es?4NQLg<pjcIK#'
        b'Ed0w*F<@{FbufUZg9%esGx>4Md6PP-3*l>*%nI%ge5a@5&hk2O?_$db}{GhkZb58{a0trh;juqyyp_@Z1so`sC#evu16-TIg'
        b'J!uWVDjhr==m6Oh}Iu6A4#w#!pVvsDfGHq{(oh3U;E}i}o3PIh?{s08YFz<Asip5{ng3(Odgtw&me9MbebHx6x$!<A2K#)du'
        b'7fII*ftbI%jVx0<cP1F4WR!01-LgDzIJ`gL96o?0$b!9TK!6+QGU;<C`XyK&Y)@5%0z!v%Zl<iS~WOVf81ZR3;x-CDB1u0}8'
        b'K3dyc*CfpNszcsA83a9mFZud+l>E`T40l&xX*Sbjt$3%edx6dbL^9e?}zm-USaav!M`JCP^^X@YQ!zrei0d~_S!zoh<CLu7T'
        b'Twd45)!B`}TF1i+k#uiZJ|N)H*P5H({P_|PU^ZNPLbG_Tq=e+EWhr4MRR|QEr&i&TIJ_|sVkm{0Vox-w2CmMk1OpMrY_K-(x'
        b'{f0d-wh9yn#~6D0{RBK)46N>5927!?p+l%>@|vE;>KY(1u|}Kj8W?jeWil5uRcFfDxeBUhM=)UOKop+zN8f8OJ%0%n9ni%$9'
        b'oZI!XI|BR9fmmHx9F;P|m35v;!B#=-{2Otp?7HAEa^+pkXLSb((T;Mgfws`qS%6R~^1g101)9n;KJaPx*sHoe8DS)UpPlKuW'
        b'!B@L}fm16M&LkaHfk2(=9d{+)s2>tblU@US3RI3;Ijt!|$%kg+lTV#UYmFA7DdWm`Pr42Ht_pwFz*!DmT%t@8BX{!Jz1qXEq'
        b'uDrmJ1muHCQF{r~<-T<2dnXU1O6WMoR?{yBu&@fTAXv->?!m)TR_F>l?dmRwJz_k5PX1<arkaJJZoj^Os>Hp}dVAwoBO*&MM'
        b'$q0+-z@0D0?WM#Y+u}e<piTYjr-p}#(ClWdezRr5r2_;&YgHkABKqxi#$}GmWN_P^HuBJ(Yup%8fzPo?Pb<xP+k9XyPVUau!'
        b'eTE|6#6D4b<^7BU9rW3E~)tJJL=gpj)3*xfO%nbjWDtd)Su&`y=gagi>w0bMRlZ3fiWOo5s($AJ`vh_k_`pf;~(?c_-~U@t!'
        b'$^Dk#lflp@Z%a#JDLK$Z?8$XmCW82Ff@U=De~Jv85(pU7FHUfKKP>#p->AGzdobr=x}&%zxTLizT(??P!jf{qQX!IKrEB{<@'
        b'Bl7AyE9mGQ;bxZu$tD7E*v-?;b9v~(1RKP}V}%}8Kmg>;?;+=iYKuc&_^-_cni*#{Wf3lgX3Xf?^PhWeLDV|EnKeV1{V?T)a'
        b'%FrYiEbS-0_kUJmt{r}{sFepwp+rjhVus9vGp;{Yku&0?w2nNKmkh`sobtMS+QH0#PTp%<s2_^-11rLZ=nw`e%|9|#WaEdFx'
        b'YyP%{;Td@Qc29@Hd3T9-c(~!Jj6i}ivziMP^yW9;%rB`S!H-~Q1u;sTy$=i&ujj*wHseAz9#m6m@t}HhUbc;UOJyJd262^Ce'
        b'&Y+2TeJ!X>9v&k?Q@eI2w>b>_6;G(N>O9iK-N6EBbq8~bQbw7pZd*MK>%G{Uh?J4>j-oeoex!E&)#(%2Sn-$b-#PFY?WKhSp'
        b'UQ;cEa{hp55%L)nljwIMrUP;V^EdV8eoS{C0{3_l9^rWSO(By#K4_J!jt^Jvwq6Ue!4N<{0r^l`;+tAA73#ta{_15jb@IaLz'
        b'{ad(?Qqn*MHc?2CL~SuCv`J{5(D6uvkJZklM<Z0brb!9zn$7q<@~Y%J;o*qfpFnCa<P^9nrNzs|hP<9>X?Vy<AE6w@bS;v;^'
        b'B4#Vqz9$87i0w#TzGu(no&nTd0!C740MmhBb@?}-xnTs)U+5Bvof^f9vt!>q-*AE`!fy{lbOcACUX>#yQ_VEFIXJ`?L<#p*+'
        b'WAOGJN^%m08gs3+ico=8_TasUsf<Ph+`W?dvEQ)iG9HAp$=NcinBV#Z78T9d(+gl&W7C>#iM!WO1BbVugqr<fd?LIZ7uelKE'
        b'4@o&ndZ_kJ5)Z$AJP*6SyoH;=1Ks<uDBdO70F6$1xFub2NG0$&*QQ88BQBMGj17t8Q;nQTqkdpdnDg$<p!f6?sI~dXnonB#h'
        b'&$92N*;hHY1QWKQxEET=Gpc0*~!6xnI}5UbFOn%CwHx@K$)zxL54P1rY?T<<RWv;?a%3R#aO8DLADRN+aF)VZO!PBRoMA_Zp'
        b'~{<yP+5RYN_>`i5-K{-cQ1gQBc)IXvlOxNo9WCBcgO*6PMXO01piG9MxgKqKBmDCv8W7y*29m#X^m>UaccJALB86Y8Rj$u3C'
        b'w|J_*!Ll|(wq-W-8AOGE7*AKCK&aiC4o&qe9PoqsDX>OlrL44}#g|JlJLIkUNu>1b$iI6!W5roO>WD9ocv`{Xw61CC6hYCed'
        b'D3c!I;-xK#xzd2S4WZZQuH;VMWr0PnMr-lK>z;>cV?`VD%7x57o;Uxsm^vJ~kiuUj)g$^=hVkH1^qMz%x!)yGQm7sG2HFWAX'
        b'p``@Z@ZM3C1BoH(Nddn8!szL*v=4pds{SH-DNz4sfG`2KCo?X{#98s`ur$gku+S_8OHU?UIkuo9A^MSmhVH^HW*yQq3Xgn)H'
        b'O!k-(tAJ&K2~%ElNvx3pB@2XzLWk(J|95TJVcp-!C3E=fTANJOf@Rc)=CS%>S5;K1mTm3lrRDIHNYCh}Pg%kwtSQTH9*d9oJ'
        b'wB0snck_xdwu96N+z8dO#S6s7r#PTVb(gkIMY(0++fSnZj%Fcmgj##O>t*jnZMvx^B4L#@Jl?V9--0+v>iO&$%Pt2&S6Rf+$'
        b'{?4WHiU*-XzYd!egIe%Ao7@%RxJHu8FaD_mauj{a3Qd<27;9TB3Ce=g}-2+BdUzH!_VcL2Y(on6r;@2_~?}UT32Sk#$zWa3f'
        b'Jp$t0^S`dilb_IqeTf~x^4$4bE%~tkFbUt$Q>8cBqJU+UR0xn!Eizb{RS*?kmMcV7w1EbEI8a9xms8n_{LKPbssvCHy*0cCm'
        b'HgFoyhv`HuH<)h>2E3jdjWT0ng#D_%*>1j&yFbW*;d`*v9jtatfCX^>-KV%$e+Way5LtG86dZ7Ap=}UdcnM2A!Kk39A0xFF8'
        b'`5*ITa3SIh3+?yyEmw#RF|le?Rj;$LCK#(VFWH&S8A*0BquDn>R+OPfKC$ih;??>+z+*R9R9$K?GJ(Z;=i+S;pzxp7dtG(49'
        b'a=grnuPE-{W`iefk{r$v3^^Kz1{4dgJ7b@m~PDxSWVfZh?<Y`Im^!4rci5Gb4SOnLppngGmfY9DtK2=$b!P>K!>IgdSxRL}+'
        b'kv^uTvDWX>EFis8buSxhkCXwH`a~Y&$J5*hQz6p%YuV$*?4b*<M@fg>8N^J4J^}CTTA=q7z0=ofdwBOUhd3RkoKnn^2*)%WN'
        b'tS_Y?y>n7fq{ShOr-F&-5TB<m_@cE~OEu-L&kw9-#)*NDm-xJ=+~G0UxrYrhgGVd5*D3Ymv7Az=H{CcB^18-`YZXu3L~y&Q<'
        b'H2*R2oLUPZ@*FHJkl76MM`U1L86%m)j1_Bs2EdS1=QD1s=n20U*2F1EK{0ao)xYtb;7D1%Rfh-pve+SznZD?rnF`7?0Fc-fh'
        b'AS0)>%9~I<;O3)gBa^pGX+7fm=Q&k6-W}ZFC{PjIdXylUWUm29Z@PwLsRsVaMpTR7*UTRWsj7#Sf~iTM5v>wA??7(w2&a0wQ'
        b'|e=h*b=E{c-_PN@gkZ(eP0H3u=*e?Te5!>XznQn42RFeVDPQJ8~CEd(S6_DBcu>CsVRVU1wOVD_2~m>dP1_+&R_7OqhRP=DX'
        b'L($wjz8!J>xij8*^6|JbChBCbB;uVeq4wMw2-dc5Ej2lhrBgmQ+BBA2`>9{Eml;iga?DXu_p~Nj)RtISh3G#nbpOQo1mbJ;Z'
        b'XOi~%5to@N(6%JjZY=!JgkWjy95a_}9v5vdz{V=iM)`q|Hs8$v9G+eFc|p%=fj}yq_CNz4CqY-5KOO*3`h*{9wlrVAqg;<<%'
        b'gXYPU&XSTZX<eq*H~WHMVdc*>f7S8uhgbvPaaZ-@o(MnW=Z>nx)3lb#|yu?gERyLTv2jMw&x%V#1ukXW%<6bHpQHi`3IyH6-'
        b'QjKmQWPg1*qvVtLO|AgCTgCPLub#&e-+9A03s1=cg{tc@)rTndctYp1gwxJpz&%rTfz!Qi0Z9{FT$WH%%e*nvZPKRaQTE7r_'
        b'J?WGPu<T#`L-8qV!+jL2&#-Flk>R+}q5JV~iyNm#~dn2536OC911IglAHdiR;|!(0ULTD}e9ab?kW0S0%^-Q9VU&z}MuOnYf'
        b'lqU<opN}40Fi^K+J(!^|z9$H8JE3LYi5kQW;_Z-YS{-M=j1m8~%Y)mFcwx;w*QLJ19`29Y0<!Tk_2EbtV>vHQ;S9(sttmvZ('
        b'>^bs0I~O@s+4N=W4PwX)9z9YTd;fz;#+hYR&G1czVQn{+%3nfgloG1dk!>4&o0R`V#SH!IM!aM7d0ox4?}7(<#OQu=#j^xHx'
        b'RBhRdX+DaF`s6&S}Ec6L4LEEh)#V3-g*`)z#2x=`UwZ8%2_z%@7%lp5&<1zdw1XYbk6by=-8R%P1&t>!5ef0o-f+IYog;QMi'
        b'oA~tTQG?|AHxq3+xU0z@=o7GNcMUBV_%x)~#*tX9K2{yFydOuGxl@pxIg+thVo0{zWZwe8V9UG<y0Qw#mRFP@(tRslLKR`*0'
        b'jFZn`yP5Lt)=35|{D6P~XPZIFA~n8}*|b+@`YCJzU5*1Y5viOQD<K#=imyYzjr!#Hr<E|t%SeBw1D_WK*h=RK$L4?02))Yut'
        b'sJ?r)k<AC2UPVG;Xm-w#ta@lo>%C)S-H-=_;TUVw9Kq7J0&F1)Z2k`VnUvb#=yc_I5U@H%A!J2hA1hhvLo=^T!SJV4nqe4B_'
        b'dTG<APwhnTU~EAD+}^OoqhY8>g~rGWJ2B_q_uorj3EtH>(95>zPPEXa*h!G<u2NHFm?vS5<$6>7oQ&X|lV!xkNzb6AEW8yZw'
        b'3y=yHymCsSyYg47P8FbeJRr2S@HGPG5M+=IZX^H*1IBKU6rv3crN3hBA|cA!%BenoFDE%6q?W8BZm%Tn$&e3{bK|K9DUny+G'
        b'9`09X#9|w~%fgt#KUp%izwR46#!p5kS9XsEpLOm&ltsw2uP|R-{vV)qV5Ut&0cgk=?Uq>+)#W9caLVS4Sif+Q)rNfarB<A1%'
        b'WuYaI5{h%A$#cY~dIPZk1QqkG+NhrIuG6GAG9=1vY(@&no^H2ze4AUbNMfd+vyN;W#TAHC6e2!O=BFP^jRNBPS^nEy^4k#7{'
        b'TGppbVhRPW-6?`_Zi$YPR%YE#wOo6r(Ag_or)bK&*0RnI@viB8lsUlk(ZL^bDqg|TF^Pe@NzV<0R#ji`FLK;Go6ujTb6DP<T'
        b'fy47d-yx}Wn_dp&EPmpmD73f6==OQe?cmLIUwWfq!(D5k%*baKWAY#SHsS%9m5gK22-`QhKbjjjXprA_L21`zIf%;%&-<+Ab'
        b'L|Bl<aQ1^(p{``(1c-y9<wJuU65IeTLoA&S9#r`TT&9v*gK<hGbOZee`e$fP%)8fftc+XhLHQXRZ35GtF$WuWvyc5KVQ>5$A'
        b'$ktp_-B}'
    ),
}


if __name__ == "__main__":
    main()
