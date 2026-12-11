"""Pure-stdlib exact verification of auxiliary finite witnesses used in the proofs.

Verifies:
  1. All 246 admissible connected simple sextic circulant fibres of order
     7 <= h <= 18 for unit stacks (both even and odd periods via the
     seven-position alternating-matching path certificate, plus physical
     2-layer and 3-layer Hamilton-decomposition traces for all 246 triples).
  2. The 7 four-position omission-word witnesses classifying doubled-square
     and doubled-order-4 cyclic quotients (m = 2, 3, 4 across Klein and
     quarter-turn seams).
  3. The 2 five-position unit-seam omission-word witnesses at period m = 3
     (r = 1, 2) completing the c = 1 doubled-cycle quotient classification.
  4. The six-involution binary split-availability table across all 10 linear
     equivalence classes (0 failures at m = 2, odd m >= 3, even m >= 4).
"""

from itertools import combinations
from math import gcd


def _gcd_all(*vals):
    g = 0
    for v in vals:
        g = gcd(g, v)
    return g


def _require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def _neighbours(cycle):
    n = len(cycle)
    return {v: {cycle[j - 1], cycle[(j + 1) % n]} for j, v in enumerate(cycle)}


def _hamiltons(adj):
    def visit(path, remaining):
        if not remaining:
            if 0 in adj[path[-1]] and path[1] < path[-1]:
                yield tuple(path)
            return
        for v in sorted(adj[path[-1]] & remaining):
            yield from visit(path + [v], remaining - {v})

    yield from visit([0], set(adj) - {0})


def _subtract(adj, cycle):
    used = _neighbours(cycle)
    return {v: edges - used[v] for v, edges in adj.items()}


def _last_cycle(adj):
    path = [0, min(adj[0])]
    while path[-1] != 0:
        a, b = path[-2:]
        nxt = adj[b] - {a}
        if len(nxt) != 1:
            return None
        path.append(next(iter(nxt)))
    if len(path) == len(adj) + 1:
        return tuple(path[:-1])
    return None


def _factor_sextic_circulant(w, steps):
    unit = [d for d in steps if gcd(w, d) == 1]

    def natural(d):
        return tuple((j * d) % w for j in range(w))

    if len(unit) == 3:
        return tuple(natural(d) for d in steps)
    adj = {v: {(v + t * d) % w for d in steps for t in (-1, 1)} for v in range(w)}
    first = next((d for d in unit if _gcd_all(w, *(set(steps) - {d})) == 1), None)
    choices = (natural(first),) if first is not None else _hamiltons(adj)
    for a in choices:
        rest = _subtract(adj, a)
        for b in _hamiltons(rest):
            c = _last_cycle(_subtract(rest, b))
            if c is not None:
                return a, b, c
    raise RuntimeError(f"no sextic Hamilton decomposition for w={w}, steps={steps}")


def _is_seven_path(edges, vertices):
    adj = {v: [] for v in vertices}
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    degs = sorted(len(adj[v]) for v in vertices)
    if degs != [1, 1, 2, 2, 2, 2, 2]:
        return False
    seen = set()
    todo = [vertices[0]]
    while todo:
        u = todo.pop()
        if u not in seen:
            seen.add(u)
            todo.extend(adj[u])
    return len(seen) == 7


def _find_seven_position_path(factors):
    adj = [_neighbours(f) for f in factors]

    def extend(path, used):
        n = len(path) - 1
        if n == 6:
            v = sorted(path)
            succ = dict(zip(v, v[1:] + v[:1]))
            edges = list(zip(path, path[1:]))
            e_match, o_match = edges[::2], edges[1::2]
            if all(
                _is_seven_path(e_match + [(succ[a], succ[b]) for a, b in top], v)
                for top in (e_match, o_match)
            ):
                return tuple(path)
            return None
        for j in range(3):
            mark = (n % 2, j)
            if mark in used:
                continue
            for v in sorted(adj[j][path[-1]] - set(path)):
                ans = extend(path + [v], used | {mark})
                if ans is not None:
                    return ans
        return None

    for start in factors[0]:
        ans = extend([start], set())
        if ans is not None:
            return ans
    raise RuntimeError("no seven-position alternating matching path found")


def _trace_unit_stack_from_seven_path(w, factors, path, m):
    """Build physical m-layer unit stack over C_w and trace all 4 Hamilton cycles."""
    edges_path = list(zip(path, path[1:]))
    adj_f = [_neighbours(f) for f in factors]
    # Map each of the 6 path edges to its unique fibre factor colour in {1, 2, 3}
    L_by_col = {}
    R_by_col = {}
    for idx, (u, v) in enumerate(edges_path):
        found = [j + 1 for j in range(3) if v in adj_f[j][u]]
        _require(len(found) == 1, f"ambiguous factor colour for edge {(u, v)}")
        col = found[0]
        target = L_by_col if idx % 2 == 0 else R_by_col
        _require(col not in target, f"duplicate factor colour {col}")
        target[col] = (u, v) if u < v else (v, u)
    _require(set(L_by_col) == {1, 2, 3} and set(R_by_col) == {1, 2, 3}, "incomplete colours")

    n = m * w
    # Edge list with unique IDs: (u, v, colour)
    coloured = {0: [], 1: [], 2: [], 3: []}
    # Horizontal edges in each layer (initially factor colours 1, 2, 3)
    horiz_col = {}
    for j in range(3):
        f = factors[j]
        col = j + 1
        for k in range(w):
            a, b = f[k], f[(k + 1) % w]
            ek = (a, b) if a < b else (b, a)
            for lay in range(m):
                horiz_col[(lay, ek)] = col
    # Vertical edges: internal interfaces 0..m-2 (identity), seam m-1 (shift +1)
    vert_col = {}
    for lay in range(m):
        for x in range(w):
            vert_col[(lay, x)] = 0

    # Switch along L, R, L, R, ... on internal interfaces 0..m-2
    for lay in range(m - 1):
        match = L_by_col if lay % 2 == 0 else R_by_col
        for col, (a, b) in match.items():
            _require(horiz_col[(lay, (a, b))] == col, "bad lower horiz colour")
            _require(horiz_col[(lay + 1, (a, b))] == col, "bad upper horiz colour")
            _require(vert_col[(lay, a)] == 0 and vert_col[(lay, b)] == 0, "bad vert colour")
            horiz_col[(lay, (a, b))] = 0
            horiz_col[(lay + 1, (a, b))] = 0
            vert_col[(lay, a)] = col
            vert_col[(lay, b)] = col

    for (lay, (a, b)), col in horiz_col.items():
        coloured[col].append((lay * w + a, lay * w + b))
    for (lay, x), col in vert_col.items():
        nxt_lay = (lay + 1) % m
        nxt_x = (x + 1) % w if lay == m - 1 else x
        coloured[col].append((lay * w + x, nxt_lay * w + nxt_x))

    # Verify exact edge count and Hamiltonicity of all 4 factors
    total_edges = sum(len(coloured[c]) for c in range(4))
    _require(total_edges == 4 * n, f"edge count mismatch: {total_edges} != {4 * n}")
    for c in range(4):
        inc = [[] for _ in range(n)]
        for eid, (u, v) in enumerate(coloured[c]):
            inc[u].append((eid, v))
            inc[v].append((eid, u))
        _require(all(len(row) == 2 for row in inc), f"deg != 2 in unit stack colour {c}")
        cur, prev_e, cnt = 0, -1, 0
        seen = [False] * n
        while not seen[cur]:
            seen[cur] = True
            cnt += 1
            (e0, v0), (e1, v1) = inc[cur]
            if e0 == prev_e:
                prev_e, cur = e1, v1
            else:
                prev_e, cur = e0, v0
        _require(cnt == n and cur == 0, f"non-Hamiltonian unit stack w={w} m={m} col={c}")


def verify_small_unit_stacks_246():
    expected_counts = {
        7: 1, 8: 1, 9: 4, 10: 4, 11: 10, 12: 10,
        13: 20, 14: 19, 15: 35, 16: 34, 17: 56, 18: 52,
    }
    total = 0
    for w in range(7, 19):
        cnt = 0
        for jumps in combinations(range(1, (w + 1) // 2), 3):
            if _gcd_all(w, *jumps) != 1:
                continue
            factors = _factor_sextic_circulant(w, jumps)
            path = _find_seven_position_path(factors)
            # Physically trace 2-layer and 3-layer stacks for every single triple
            _trace_unit_stack_from_seven_path(w, factors, path, 2)
            _trace_unit_stack_from_seven_path(w, factors, path, 3)
            cnt += 1
        _require(cnt == expected_counts[w], f"count mismatch at w={w}: {cnt} != {expected_counts[w]}")
        total += cnt
    _require(total == 246, f"total mismatch: {total} != 246")
    return total


def _verify_omission_witness(w, perm, incoming, words, require_mixed_start=False):
    m = len(words)
    n = m * w
    b = [int(ch) for ch in incoming]
    _require(len(b) == w and len(perm) == w, "bad witness length")
    if require_mixed_start:
        _require(set(b) == {0, 1, 2}, f"start interface not mixed: {incoming}")
    edges_by_col = {0: [], 1: [], 2: []}
    cur_in = list(b)
    for lay, word in enumerate(words):
        o = [int(ch) for ch in word]
        _require(len(o) == w, "bad omission word length")
        for h in range(w):
            u = lay * w + h
            v = lay * w + ((h + 1) % w)
            for c in (0, 1, 2):
                if c != o[h]:
                    edges_by_col[c].append((u, v))
        nxt_in = [0] * w
        for h in range(w):
            pair = [o[(h - 1) % w], o[h]]
            _require(cur_in[h] in pair, f"degree equation violated at lay={lay} h={h}")
            out_c = pair[1] if pair[0] == cur_in[h] else pair[0]
            if lay < m - 1:
                edges_by_col[out_c].append((lay * w + h, (lay + 1) * w + h))
                nxt_in[h] = out_c
            else:
                dst = perm[h]
                _require(out_c == b[dst], f"seam mismatch at h={h}: {out_c} != {b[dst]}")
                edges_by_col[out_c].append((lay * w + h, dst))
        cur_in = nxt_in
    for c in (0, 1, 2):
        _require(len(edges_by_col[c]) == n, f"colour {c} edge count {len(edges_by_col[c])} != {n}")
        inc = [[] for _ in range(n)]
        for eid, (u, v) in enumerate(edges_by_col[c]):
            inc[u].append((eid, v))
            inc[v].append((eid, u))
        _require(all(len(row) == 2 for row in inc), f"deg != 2 in colour {c}")
        cur, prev_e, cnt = 0, -1, 0
        seen = [False] * n
        while not seen[cur]:
            seen[cur] = True
            cnt += 1
            (e0, v0), (e1, v1) = inc[cur]
            if e0 == prev_e:
                prev_e, cur = e1, v1
            else:
                prev_e, cur = e0, v0
        _require(cnt == n and cur == 0, f"non-Hamiltonian omission witness colour {c}")


def verify_omission_word_tables():
    # 7 four-position witnesses for doubled-square / doubled-order-4 classification
    w4_table = [
        ((2, 3, 0, 1), "0012", ["0112", "2101"], False),
        ((1, 0, 3, 2), "0011", ["0012", "0012"], False),
        ((1, 0, 3, 2), "0012", ["0012", "1012", "0121"], True),
        ((0, 1, 2, 3), "0012", ["0012", "1012", "1102", "0102"], True),
        ((2, 3, 0, 1), "0012", ["0012", "0012", "0112", "2101"], True),
        ((1, 2, 3, 0), "0011", ["0012", "0102"], False),
        ((1, 2, 3, 0), "0012", ["0012", "0012", "0120"], True),
    ]
    for perm, inc, words, mixed in w4_table:
        _verify_omission_witness(4, perm, inc, words, mixed)

    # 2 five-position unit-seam witnesses at m = 3 (r = 1, 2)
    w5_table = [
        ((1, 2, 3, 4, 0), "00012", ["00012", "00012", "00120"], True),
        ((2, 3, 4, 0, 1), "00012", ["00112", "20121", "12020"], True),
    ]
    for perm, inc, words, mixed in w5_table:
        _verify_omission_witness(5, perm, inc, words, mixed)
    return len(w4_table), len(w5_table)


def verify_six_involution_split_table():
    def span(vecs):
        v = {0}
        for b in vecs:
            v |= {x ^ b for x in v}
        return v

    classes = [
        (1, 2, 3, 4, 5, 6),
        (1, 2, 3, 8, 16, 24),
        (1, 2, 3, 8, 16, 25),
        (1, 2, 4, 7, 16, 19),
        (1, 2, 4, 6, 16, 18),
        (1, 2, 3, 8, 16, 32),
        (1, 2, 4, 7, 16, 32),
        (1, 2, 4, 8, 15, 32),
        (1, 2, 4, 8, 16, 31),
        (1, 2, 4, 8, 16, 32),
    ]
    for I in classes:
        E = span(I)
        for m in (2, 3, 4):
            for t in E:
                passed = False
                for y, z in combinations(I, 2):
                    X = [x for x in I if x != y and x != z]
                    K = span(X)
                    if y not in K and z not in K:
                        if (
                            (y ^ z) not in K
                            or m == 2
                            or (m == 3 and t not in K)
                            or (m == 4 and t in K)
                        ):
                            passed = True
                    P = span((y, z, t))
                    imgs = [min(x ^ u for u in P) for x in X]
                    if 0 not in imgs and all(imgs.count(v) != 3 for v in set(imgs)):
                        passed = True
                _require(passed, f"split failure for I={I}, m={m}, t={t}")
    from verifiers.verify_certificates import _enum_rel_code_orbits, _rel_code_canonical_of_cols
    exp_orbs = {6: {(6,)}}
    for rank in (3, 4, 5):
        exp_orbs[rank], _ = _enum_rel_code_orbits(6, rank)
    seen_orbs = {3: set(), 4: set(), 5: set(), 6: set()}
    for I in classes:
        r = 0
        E = span(I)
        while (1 << r) < len(E):
            r += 1
        sig = (6,) if r == 6 else _rel_code_canonical_of_cols(list(I))
        _require(sig in exp_orbs[r] and sig not in seen_orbs[r], f"bad/dup e6 split class {I}")
        seen_orbs[r].add(sig)
    for rank in (3, 4, 5, 6):
        _require(seen_orbs[rank] == exp_orbs[rank], f"incomplete e6 split classes at rank {rank}")
    return len(classes)


def main():
    n_small = verify_small_unit_stacks_246()
    n_w4, n_w5 = verify_omission_word_tables()
    n_e6 = verify_six_involution_split_table()
    print(
        f"Verified {n_small}/246 small unit-stack fibres (7<=h<=18, 2- and 3-layer traces), "
        f"{n_w4} width-4 and {n_w5} width-5 omission witnesses, and {n_e6} six-involution split classes."
    )


if __name__ == "__main__":
    main()
