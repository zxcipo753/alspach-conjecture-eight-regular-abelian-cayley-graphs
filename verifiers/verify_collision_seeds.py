"""Emit the marked seed tuples from section 3. The default output gives counts."""


def _require(cond, msg='verification failed'):
    if not cond:
        raise RuntimeError(msg)

from argparse import ArgumentParser
from itertools import combinations, permutations, product


def extend(add, n, v):
    size = len(add)
    return tuple(
        tuple(
            (i // size + j // size) % n * size
            + add[add[i % size][j % size]][v if i // size + j // size >= n else 0]
            for j in range(size * n)
        )
        for i in range(size * n)
    )


E = tuple(tuple(i ^ j for j in range(4)) for i in range(4))


def inverse(add, x):
    return add[x].index(0)


def labelled(add, generators):
    # Breadth-first normal forms in the ordered alphabet recover the whole group.
    order = [0]
    number = {0: 0}
    rows = []
    for u in order:
        row = []
        for s in generators:
            v = add[u][s]
            if v not in number:
                number[v] = len(order)
                order.append(v)
            row.append(number[v])
        rows.append(tuple(row))
    _require(len(order) == len(add), "verification failed: len(order) == len(add)")
    return tuple(rows), number


def stacks():
    raw = []

    def emit(source, add, a, b, lengths, twists):
        for L, t in product(lengths, twists):
            if t:
                raw.append((source, add, a, b, L, t))

    for v in (1, 3):  # i = 1, j = 2
        B = extend(E, 2, v)
        a = 4
        for d in set(range(4)) - {0, v}:
            emit("inside", B, a, B[a][d], (2, 3), range(8))
        for d in range(1, 8):
            H = extend(B, 2, d)
            emit("prism", H, a, 8, (3,), range(8))
            emit("antipode", H, a, 8, (2,), range(8, 16))
    for v in range(4):
        H = extend(E, 4, v)
        for d in (1, 2, 3):
            for r in range(4):
                emit("width4", H, 4, H[4][d], (3 if r % 2 == 0 else 2,), range(4 * r, 4 * r + 4))
    result = {}
    cache = {}
    for source, add, a, b, L, t in raw:
        if len(add) == 8 and t < 4:  # K8 minus a matching, previously verified binary twists
            continue
        key = add, a, b
        if key not in cache:
            maps = []
            for i, j in ((1, 2), (2, 1)):
                for c, d in ((a, b), (b, a)):
                    for x, y in product((c, inverse(add, c)), (d, inverse(add, d))):
                        maps.append(labelled(add, (i, j, x, y)))
            cache[key] = maps
        canon = min((rows, min(nums[t], nums[inverse(add, t)])) for rows, nums in cache[key])
        result.setdefault((L, *canon), set()).add(source)
    return result


def arms():
    result = set()
    for v in (1, 3):
        add = extend(E, 2, v)
        u = 2 if v == 1 else 1
        # Sort the transported shifts in the h+4q order used in the report.
        enc = {}
        for q in range(2):
            z = u if q else 0
            for h in range(4):
                enc[z] = h + 4 * q
                z = add[z][4]
        # Fix the translation-invariant terminal matching for the transported Gray cap.
        S = {1, 2, 4, inverse(add, 4)}
        nbr = [{add[x][d] for d in S} for x in range(8)]
        maps = []
        for tail in permutations(range(1, 8)):
            g = (0, *tail)
            if any({g[y] for y in nbr[x]} != nbr[g[x]] for x in range(8)):
                continue
            if {g[1], g[2]} != {1, 2} or any(
                g[add[x][m]] != add[g[x]][g[m]] for x in range(8) for m in (1, 2)
            ):
                continue
            # Some fibre automorphisms conjugate only part of B's translation group back to B.
            m = {
                z: g[z] for z in range(8) if all(g[add[x][z]] == add[g[x]][g[z]] for x in range(8))
            }
            if m not in maps:
                maps.append(m)
        for k, l in ((1, 2), (1, 3), (2, 2), (2, 3), (3, 3)):
            lengths = (1, k, l)
            for p, q in product(range(8), repeat=2):
                if max(p, q) < 4 or k == 1 and p == 0:
                    continue
                shifts = (0, p, q)
                choices = []
                for perm in permutations(range(3)):
                    if tuple(lengths[i] for i in perm) != lengths:
                        continue
                    ref = inverse(add, shifts[perm[0]])
                    shifts2 = [add[ref][shifts[i]] for i in perm[1:]]
                    for g in maps:
                        if all(z in g for z in shifts2):
                            choices.append(tuple(enc[g[z]] for z in shifts2))
                result.add((v, k, l, *min(choices)))
    return result


def decorated(adj, perm):
    back = [0] * len(perm)
    for i, j in enumerate(perm):
        back[j] = i
    return tuple(tuple(sorted(row)) for row in adj), tuple(perm), tuple(back)


def refine(graph, colours):
    adj, tw, back = graph
    while True:
        keys = [
            (c, colours[tw[i]], colours[back[i]], tuple(sorted(colours[j] for j in adj[i])))
            for i, c in enumerate(colours)
        ]
        palette = sorted(set(keys))
        idx = {row: i for i, row in enumerate(palette)}
        new = tuple(idx[row] for row in keys)
        if len(palette) == len(set(colours)):
            return new, tuple((key, new.count(i)) for i, key in enumerate(palette))
        colours = new


def signature(graph):
    return refine(graph, (1,) + (0,) * (len(graph[0]) - 1))[1]


def isomorphic(g, h):
    def match(left, right):
        left, sl = refine(g, left)
        right, sr = refine(h, right)
        if sl != sr:
            return False
        groups = [[i for i, c in enumerate(left) if c == j] for j in sorted(set(left))]
        choices = [v for v in groups if len(v) > 1]
        if not choices:
            f = [right.index(c) for c in left]
            return all(
                {f[x] for x in g[0][i]} == set(h[0][f[i]]) and f[g[1][i]] == h[1][f[i]]
                for i in range(len(f))
            )
        cell = min(choices, key=len)
        v = cell[0]
        for w, c in enumerate(right):
            if c == left[v]:
                a, b = list(left), list(right)
                a[v] = b[w] = max(left) + 1
                if match(tuple(a), tuple(b)):
                    return True
        return False

    start = (1,) + (0,) * (len(g[0]) - 1)
    return match(start, start)


def old_stacks():
    xor = lambda n: tuple(tuple(i ^ j for j in range(n)) for i in range(n))
    X = xor(16)
    for p, q in combinations(set(range(1, 16)) - {1, 2, 4, 8}, 2):
        S = (1, 2, 4, 8, p, q)
        adj = [[add[s] for s in S] for add in X]
        for t in range(1, 16):
            graph = decorated(adj, [row[t] for row in X])
            for L in (2, 3):
                yield L, graph
    for I in ((1, 2, 3, 4), (1, 2, 4, 7)):
        for v in range(1, 8):
            add = extend(xor(8), 2, v)
            S = (*I, 8, inverse(add, 8))
            adj = [[row[s] for s in S] for row in add]
            for t in range(1, 16):
                yield 3 if t < 8 else 2, decorated(adj, [row[t] for row in add])


def new_stacks():
    # Directed twist (and inverse) plus fibre adjacency; every graph here is transitive.
    known = {}
    for L, graph in old_stacks():
        key = L, signature(graph)
        bucket = known.setdefault(key, [])
        if not any(isomorphic(other, graph) for other in bucket):
            bucket.append(graph)
    result = []
    for key in sorted(stacks()):
        L, rows, t = key
        n = len(rows)
        if n == 8:
            continue  # section 3 gives four explicit path-cover certificates
        adj = [set(out) for out in rows]
        for i, out in enumerate(rows):
            for j in out:
                adj[j].add(i)
        # In the ordered Cayley table, follow the same root-to-t word from every vertex.
        seen = {0: ()}
        queue = [0]
        for i in queue:
            for letter, j in enumerate(rows[i]):
                if j not in seen:
                    seen[j] = (*seen[i], letter)
                    queue.append(j)
        perm = []
        for i in range(n):
            for letter in seen[t]:
                i = rows[i][letter]
            perm.append(i)
        graph = decorated(adj, perm)
        bucket = known.setdefault((L, signature(graph)), [])
        if not any(isomorphic(other, graph) for other in bucket):
            bucket.append(graph)
            result.append(key)
    return result


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--list", action="store_true", help="print every canonical tuple")
    args = parser.parse_args()
    A = arms()
    B = new_stacks()
    print("Three-arm requests:", len(A))
    for v in (1, 3):
        print(
            "  v =",
            v,
            [
                sum(row[:3] == (v, k, l) for row in A)
                for k, l in ((1, 2), (1, 3), (2, 2), (2, 3), (3, 3))
            ],
        )
    print("Stack requests:", len(B))
    for size in (8, 16):
        print(
            "  order", size, [sum(key[0] == L and len(key[1]) == size for key in B) for L in (2, 3)]
        )
    if args.list:
        for row in sorted(A):
            print("arm", *row)
        for key in sorted(B):
            print("stack", key)
