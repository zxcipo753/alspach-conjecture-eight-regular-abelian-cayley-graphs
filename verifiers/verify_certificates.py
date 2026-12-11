"""Standalone pure-stdlib, zero-float, zero-assert master verifier for all finite octic certificates.

Verifies all 7,552 certificates across:
  1. e = 8 (24 direct binary certificates),
  2. e = 6 (98 transverse binary-fibre certificates),
  3. e = 4 exceptional (76 transverse certificates),
  4. e = 4 ordinary Gray-cap (225 canonical multi-layer transverse certificates),
  5. e = 2 Double Cut-and-Cap F_4 (4,113 canonical certificates: 2,706 adj + 1,407 cross),
  6. e = 2 bounded-fibre bounded-fibre requests (134 three-arm + 69 order-16 stack = 203 certificates),
  7. Odd-order / all-4-odd-indices marked sextic base witnesses (2,725 composite bases, orders 21..75).
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import isqrt, prod
import os


DATA_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "data")


def _read_text(filename):
    with open(os.path.join(DATA_DIR, filename), encoding="utf-8") as fh:
        return fh.read()


def check(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def span_f2(vecs):
    s = {0}
    for v in vecs:
        s |= {x ^ v for x in s}
    return sorted(s)


def verify_hamilton_and_trans(n, edges, cols, num_colors, trans_bases, w):
    check(len(cols) == len(edges), f"color length mismatch: {len(cols)} != {len(edges)}")
    for c in range(num_colors):
        inc = [[] for _ in range(n)]
        for eid, (e, col) in enumerate(zip(edges, cols)):
            if col == c:
                u, v = e[0], e[1]
                inc[u].append((eid, v))
                inc[v].append((eid, u))
        for v in range(n):
            check(len(inc[v]) == 2, f"deg != 2 at v={v} color={c}: {len(inc[v])}")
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
        check(cnt == n and cur == 0, f"non-Hamiltonian color {c}: cnt={cnt}/{n}, end={cur}")

    for bi, base in enumerate(trans_bases):
        in_col = [-1] * w
        out_col = [-1] * w
        adj = [[[] for _ in range(w)] for _ in range(num_colors)]
        tag_in = 10 * bi + 1
        tag_out = 10 * bi + 2
        tag_hor = 10 * bi + 3
        for (u, v, _, tag), col in zip(edges, cols):
            if tag == tag_in:
                x = (u - base) if (base <= u < base + w) else (v - base)
                check(0 <= x < w and in_col[x] == -1, f"bad in-stub bi={bi} x={x}")
                in_col[x] = col
            elif tag == tag_out:
                x = (u - base) if (base <= u < base + w) else (v - base)
                check(0 <= x < w and out_col[x] == -1, f"bad out-stub bi={bi} x={x}")
                out_col[x] = col
            elif tag == tag_hor:
                xu, xv = u - base, v - base
                check(0 <= xu < w and 0 <= xv < w, f"bad hor edge bi={bi}")
                adj[col][xu].append(xv)
                adj[col][xv].append(xu)
        check(-1 not in in_col and -1 not in out_col, f"missing stubs bi={bi}")
        for c in range(num_colors):
            vis = [False] * w
            for s in range(w):
                if vis[s]:
                    continue
                stk = [s]
                vis[s] = True
                vc = 0
                es = 0
                inc_c = 0
                out_c = 0
                while stk:
                    u = stk.pop()
                    vc += 1
                    es += len(adj[c][u])
                    if in_col[u] == c:
                        inc_c += 1
                    if out_col[u] == c:
                        out_c += 1
                    for nb in adj[c][u]:
                        if not vis[nb]:
                            vis[nb] = True
                            stk.append(nb)
                check(
                    es == 2 * (vc - 1) and inc_c == 1 and out_c == 1,
                    f"non-transverse layer bi={bi} color={c}: vc={vc} es={es} in={inc_c} out={out_c}",
                )




def _gl_f2(d):
    """Return all invertible d x d binary matrices (rows as bitmasks)."""
    vecs = list(range(1, 1 << d))
    mats = []
    def bt(rows, span):
        if len(rows) == d:
            mats.append(tuple(rows))
            return
        for v in vecs:
            if v not in span:
                new_span = span | {x ^ v for x in span}
                bt(rows + [v], new_span)
    bt([], {0})
    return mats


def _parity(x):
    return bin(x).count("1") & 1


def _canonical_rel_mult(d, mult, gl):
    """Canonicalize column-type multiplicity tuple of length 2^d under GL(d, 2)."""
    n_types = 1 << d
    best = None
    for rows in gl:
        # Map column type t in F_2^d -> M*t
        out = [0] * n_types
        for t in range(n_types):
            c = mult[t]
            if c:
                mt = 0
                for r_idx, row in enumerate(rows):
                    if _parity(row & t):
                        mt |= (1 << r_idx)
                out[mt] += c
        cand = tuple(out)
        if best is None or cand < best:
            best = cand
    return best


def _enum_rel_code_orbits(n_cols, rank):
    """Enumerate all GL(d, 2) orbits of relation-code column multisets for n_cols spanning F_2^rank."""
    d = n_cols - rank
    n_types = 1 << d
    gl = _gl_f2(d)
    orbits = set()

    def gen_mult(idx, rem, cur):
        if idx == n_types - 1:
            cur.append(rem)
            # Check minimum distance >= 3 on every nonzero linear combination lam in F_2^d
            ok = True
            for lam in range(1, n_types):
                wt = 0
                for t in range(n_types):
                    if cur[t] and _parity(lam & t):
                        wt += cur[t]
                if wt < 3:
                    ok = False
                    break
            if ok:
                orbits.add(_canonical_rel_mult(d, cur, gl))
            cur.pop()
            return
        for c in range(rem + 1):
            cur.append(c)
            gen_mult(idx + 1, rem - c, cur)
            cur.pop()

    gen_mult(0, n_cols, [])
    return orbits, gl


def _rel_code_canonical_of_cols(cols):
    """Compute canonical GL(d,2) multiplicity tuple of the relation space ker(L: F_2^m -> F_2^r)."""
    m = len(cols)
    E = span_f2(cols)
    r = 0
    while (1 << r) < len(E):
        r += 1
    d = m - r
    # Find basis of kernel of L: sum_{i} x_i cols[i] == 0
    ker = []
    for mask in range(1, 1 << m):
        acc = 0
        for i in range(m):
            if (mask >> i) & 1:
                acc ^= cols[i]
        if acc == 0:
            ker.append(mask)
    # Extract linear basis of ker of size d
    basis = []
    kspan = {0}
    for v in ker:
        if v not in kspan:
            basis.append(v)
            kspan |= {x ^ v for x in kspan}
            if len(basis) == d:
                break
    check(len(basis) == d and len(kspan) == (1 << d), f"bad kernel dim for {cols}")
    # Column types in F_2^d
    mult = [0] * (1 << d)
    for i in range(m):
        t = 0
        for b_idx, bv in enumerate(basis):
            if (bv >> i) & 1:
                t |= (1 << b_idx)
        mult[t] += 1
    gl = _gl_f2(d)
    return _canonical_rel_mult(d, mult, gl)


def _is_direct_sum_product(S):
    """True iff S partitions into two nonempty even-size subsets whose F_2-spans intersect trivially."""
    m = len(S)
    full_rank = len(span_f2(S))
    for k in (2, 4):
        for comb in combinations(range(m), k):
            sub1 = [S[i] for i in comb]
            sub2 = [S[i] for i in range(m) if i not in comb]
            e1 = span_f2(sub1)
            e2 = span_f2(sub2)
            if len(e1) * len(e2) == full_rank:
                return True
    return False



def _aut_group_span(cols):
    """Compute all linear automorphisms of span(cols) preserving the set cols."""
    E = span_f2(cols)
    basis = []
    sp = {0}
    for v in cols:
        if v not in sp:
            basis.append(v)
            sp |= {x ^ v for x in sp}
    r = len(basis)
    col_set = set(cols)
    # Express every element of E in basis coordinates
    coords = {0: 0}
    for mask in range(1, 1 << r):
        val = 0
        for i in range(r):
            if (mask >> i) & 1:
                val ^= basis[i]
        coords[val] = mask
    auts = []
    for imgs in permutations(cols, r):
        if len(span_f2(imgs)) != len(E):
            continue
        # Map every element of E
        mp = {}
        ok = True
        for x, mask in coords.items():
            y = 0
            for i in range(r):
                if (mask >> i) & 1:
                    y ^= imgs[i]
            mp[x] = y
        if all(mp[c] in col_set for c in cols):
            auts.append(mp)
    check(len(auts) > 0, f"empty aut group for {cols}")
    return E, auts


def _verify_binary_manifest_completeness(man):
    """Independently regenerate all e=8, e=6, and e=4_exc catalogues and verify exact set equality."""
    # 1. e = 8 (ranks 5, 6, 7): 15 + 14 + 6 = 35 orbits + exact product flags
    expected_e8 = {}
    for rank, exp_n in ((5, 15), (6, 14), (7, 6)):
        orbs, gl = _enum_rel_code_orbits(8, rank)
        check(len(orbs) == exp_n, f"e8 rank {rank} orbit count {len(orbs)} != {exp_n}")
        expected_e8[rank] = (orbs, gl)

    seen_e8 = {5: set(), 6: set(), 7: set()}
    prod_counts = {5: 0, 6: 0, 7: 0}
    for cfg in man["e8"]:
        r = cfg["rank"]
        S = cfg["S"]
        check(r in (5, 6, 7) and len(S) == 8 and len(set(S)) == 8 and 0 not in S, f"bad e8 S={S}")
        check(len(span_f2(S)) == (1 << r), f"e8 S does not span rank {r}")
        orbs, gl = expected_e8[r]
        d = 8 - r
        canon_from_S = _rel_code_canonical_of_cols(S)
        canon_from_m = _canonical_rel_mult(d, cfg["mult"], gl)
        check(canon_from_S == canon_from_m, f"e8 S/mult mismatch at rank {r}")
        check(canon_from_S in orbs and canon_from_S not in seen_e8[r], f"duplicate/invalid e8 orbit at rank {r}")
        seen_e8[r].add(canon_from_S)
        is_prod = _is_direct_sum_product(S)
        check(is_prod == bool(cfg["is_product"]), f"e8 product flag mismatch at rank {r}, S={S}")
        if is_prod:
            prod_counts[r] += 1
    for r in (5, 6, 7):
        check(seen_e8[r] == expected_e8[r][0], f"e8 rank {r} incomplete")
    check(prod_counts == {5: 1, 6: 6, 7: 4}, f"e8 product counts wrong: {prod_counts}")

    # 2. e = 6 (ranks 3, 4, 5, 6): 1 + 4 + 4 + 1 = 10 classes, 49 nonzero twist orbits x 2 = 98
    exp_e6_orbs = {}
    for rank, exp_n in ((3, 1), (4, 4), (5, 4), (6, 1)):
        if rank == 6:
            exp_e6_orbs[6] = {(6,)}
        else:
            orbs, _ = _enum_rel_code_orbits(6, rank)
            check(len(orbs) == exp_n, f"e6 rank {rank} count {len(orbs)} != {exp_n}")
            exp_e6_orbs[rank] = orbs

    by_cols = {}
    for item in man["e6"]:
        key = tuple(item["cols"])
        by_cols.setdefault(key, []).append((item["twist"], item["L"]))
    check(len(by_cols) == 10, f"expected 10 e6 classes, got {len(by_cols)}")

    seen_e6_orbs = {3: set(), 4: set(), 5: set(), 6: set()}
    for cols_t, entries in by_cols.items():
        cols = list(cols_t)
        E = span_f2(cols)
        r = 0
        while (1 << r) < len(E):
            r += 1
        check(r in (3, 4, 5, 6) and len(set(cols)) == 6 and 0 not in cols, f"bad e6 cols {cols}")
        orb_sig = (6,) if r == 6 else _rel_code_canonical_of_cols(cols)
        check(orb_sig in exp_e6_orbs[r] and orb_sig not in seen_e6_orbs[r], f"bad/dup e6 orbit {cols}")
        seen_e6_orbs[r].add(orb_sig)
        # Independently compute Aut(E, cols) and nonzero twist orbits
        E_list, auts = _aut_group_span(cols)
        orb_of = {}
        for x in E_list:
            if x == 0:
                continue
            orb_of[x] = min(g[x] for g in auts)
        expected_reps = set(orb_of.values())
        expected_pairs = {(rep, L) for rep in expected_reps for L in (2, 3)}
        # Map each manifest twist to its canonical orbit representative
        got_pairs = set()
        for t, L in entries:
            check(t in orb_of and L in (2, 3), f"bad e6 twist/L {(t, L)}")
            pair = (orb_of[t], L)
            check(pair not in got_pairs, f"duplicate e6 twist orbit {pair}")
            got_pairs.add(pair)
        check(got_pairs == expected_pairs, f"e6 twist orbits mismatch for {cols}: {len(got_pairs)} != {len(expected_pairs)}")
    for r in (3, 4, 5, 6):
        check(seen_e6_orbs[r] == exp_e6_orbs[r], f"e6 rank {r} incomplete")

    # 3. e = 4 exceptional (3 binary classes: 2 rank-3 + 1 rank-4 -> 45 odd + 31 even = 76)
    exp_e4_r3, _ = _enum_rel_code_orbits(4, 3)
    check(len(exp_e4_r3) == 2, f"expected 2 rank-3 e4 classes, got {len(exp_e4_r3)}")
    e4_by_cols = {}
    for item in man["e4_exc"]:
        e4_by_cols.setdefault(tuple(item["cols"]), []).append(item)
    check(len(e4_by_cols) == 3, f"expected 3 e4_exc classes, got {len(e4_by_cols)}")
    seen_e4_r3 = set()
    seen_e4_r4 = 0
    for cols_t, items in e4_by_cols.items():
        cols = list(cols_t)
        E_list, auts = _aut_group_span(cols)
        r = 0
        while (1 << r) < len(E_list):
            r += 1
        if r == 3:
            sig = _rel_code_canonical_of_cols(cols)
            check(sig in exp_e4_r3 and sig not in seen_e4_r3, f"bad/dup rank-3 e4 class {cols}")
            seen_e4_r3.add(sig)
        else:
            check(r == 4, f"unexpected e4 rank {r}")
            seen_e4_r4 += 1
        # Expected odd orbits: (v, t) with v, t in E\{0} under G
        odd_canon = {}
        for v in E_list:
            if v == 0:
                continue
            for t in E_list:
                if t == 0:
                    continue
                odd_canon[(v, t)] = min((g[v], g[t]) for g in auts)
        expected_odd = set(odd_canon.values())
        # Expected even orbits: (v, e) with v in E\{0}, e in E under g in G and e -> e ^ v
        even_canon = {}
        for v in E_list:
            if v == 0:
                continue
            for e in E_list:
                cands = []
                for g in auts:
                    gv, ge = g[v], g[e]
                    cands.append((gv, ge))
                    cands.append((gv, ge ^ gv))
                even_canon[(v, e)] = min(cands)
        expected_even = set(even_canon.values())

        got_odd, got_even = set(), set()
        for it in items:
            if it["type"] == "odd":
                check(it["L"] == 3, "odd e4_exc L != 3")
                key = odd_canon[(it["v"], it["t"])]
                check(key not in got_odd, f"duplicate odd e4_exc {key}")
                got_odd.add(key)
            else:
                check(it["type"] == "even" and it["L"] == 2, "even e4_exc L != 2")
                key = even_canon[(it["v"], it["e"])]
                check(key not in got_even, f"duplicate even e4_exc {key}")
                got_even.add(key)
        check(got_odd == expected_odd, f"odd e4_exc mismatch for {cols}")
        check(got_even == expected_even, f"even e4_exc mismatch for {cols}")
    check(seen_e4_r3 == exp_e4_r3 and seen_e4_r4 == 1, "e4_exc class coverage incomplete")


def verify_e8_e6_e4exc():
    man = json.loads(_read_text("seeds_manifest.json"))
    certs = json.loads(_read_text("certs_e8_e6_e4exc.json"))
    _verify_binary_manifest_completeness(man)

    # 1. e = 8 (24 non-product direct certs + 11 product configs)
    e8_checked = 0
    e8_prod = 0
    for i, cfg in enumerate(man["e8"]):
        if cfg["is_product"]:
            e8_prod += 1
            continue
        r = cfg["rank"]
        S = cfg["S"]
        n = 1 << r
        edges = []
        for pair_idx in range(4):
            for s in (S[2 * pair_idx], S[2 * pair_idx + 1]):
                for x in range(n):
                    y = x ^ s
                    if x < y:
                        edges.append((x, y, pair_idx, 0))
        cols = certs["e8"][str(i)]
        verify_hamilton_and_trans(n, edges, cols, 4, [], 0)
        e8_checked += 1
    check(e8_checked == 24 and e8_prod == 11, f"e8 counts wrong: {e8_checked}, {e8_prod}")

    # 2. e = 6 (98 transverse certs)
    e6_checked = 0
    for i, item in enumerate(man["e6"]):
        c_list = item["cols"]
        t = item["twist"]
        L = item["L"]
        E = span_f2(c_list)
        pos = {val: idx for idx, val in enumerate(E)}
        w = len(E)
        n = L * w
        edges = []
        for lay in range(L):
            tag = 3 if lay == 0 else 0
            base = lay * w
            for pair_idx in range(3):
                for s in (c_list[2 * pair_idx], c_list[2 * pair_idx + 1]):
                    for xv in E:
                        yv = xv ^ s
                        ix, iy = pos[xv], pos[yv]
                        if ix < iy:
                            edges.append((base + ix, base + iy, pair_idx, tag))
        for lay in range(L - 1):
            tag = 2 if lay == 0 else 0
            b0, b1 = lay * w, (lay + 1) * w
            for idx in range(w):
                edges.append((b0 + idx, b1 + idx, 3, tag))
        blast = (L - 1) * w
        for xv in E:
            edges.append((blast + pos[xv], pos[xv ^ t], 3, 1))
        cols = certs["e6"][str(i)]
        verify_hamilton_and_trans(n, edges, cols, 4, [0], w)
        e6_checked += 1
    check(e6_checked == 98, f"e6 count wrong: {e6_checked}")

    # 3. e = 4 exceptional (76 transverse certs)
    e4exc_checked = 0
    for i, item in enumerate(man["e4_exc"]):
        c_list = item["cols"]
        v = item["v"]
        L = item["L"]
        E = span_f2(c_list)
        pos = {val: idx for idx, val in enumerate(E)}
        mE = len(E)
        w = 2 * mE
        n = L * w

        def add_B(b1, x1, b2, x2):
            return (b1 ^ b2, x1 ^ x2 ^ (v if (b1 and b2) else 0))

        edges = []
        for lay in range(L):
            tag = 3 if lay == 0 else 0
            base = lay * w
            for pair_idx in range(2):
                for s in (c_list[2 * pair_idx], c_list[2 * pair_idx + 1]):
                    for b in (0, 1):
                        for xv in E:
                            yv = xv ^ s
                            u = b * mE + pos[xv]
                            vtx = b * mE + pos[yv]
                            if u < vtx:
                                edges.append((base + u, base + vtx, pair_idx, tag))
            for b in (0, 1):
                for xv in E:
                    nb, ny = add_B(b, xv, 1, 0)
                    edges.append((base + b * mE + pos[xv], base + nb * mE + pos[ny], 2, tag))
        for lay in range(L - 1):
            tag = 2 if lay == 0 else 0
            b0, b1 = lay * w, (lay + 1) * w
            for h in range(w):
                edges.append((b0 + h, b1 + h, 3, tag))
        blast = (L - 1) * w
        tb = 0 if item["type"] == "odd" else 1
        tx = item["t"] if item["type"] == "odd" else item["e"]
        for b in (0, 1):
            for xv in E:
                nb, ny = add_B(b, xv, tb, tx)
                edges.append((blast + b * mE + pos[xv], nb * mE + pos[ny], 3, 1))
        cols = certs["e4_exc"][str(i)]
        verify_hamilton_and_trans(n, edges, cols, 4, [0], w)
        e4exc_checked += 1
    check(e4exc_checked == 76, f"e4_exc count wrong: {e4exc_checked}")
    return e8_checked, e6_checked, e4exc_checked


def aut_group_f2(cols):
    E = span_f2(cols)
    dim = 0
    while (1 << dim) < len(E):
        dim += 1
    basis = [1 << i for i in range(dim)]
    col_set = set(cols)
    auts = []
    for imgs in product(E, repeat=dim):
        g = {}
        for x in E:
            y = 0
            for b_idx, b_val in enumerate(basis):
                if x & b_val:
                    y ^= imgs[b_idx]
            g[x] = y
        if len(set(g.values())) != len(E):
            continue
        if {g[s] for s in cols} == col_set:
            auts.append(g)
    return E, auts


def verify_e4_gray225():
    certs = json.loads(_read_text("certs_e4_gray225.json"))
    seeds = []
    for c_list in ([1, 2, 3, 4], [1, 2, 4, 7], [1, 2, 4, 8]):
        E, auts = aut_group_f2(c_list)
        for k, l in ((1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)):
            for p in E:
                for q in E:
                    arms = [(1, 0), (k, p), (l, q)]
                    len1 = [v for ln, v in arms if ln == 1]
                    if len(len1) != len(set(len1)):
                        continue
                    cands = set()
                    for perm in permutations(arms):
                        (la, va), (lb, vb), (lc, vc) = perm
                        if (la, lb, lc) == (1, k, l):
                            for g in auts:
                                cands.add((g[vb ^ va], g[vc ^ va]))
                    if (p, q) == min(cands):
                        seeds.append((c_list, k, l, p, q))
    check(len(seeds) == 225 and len(certs) == 225, f"e4_gray225 count mismatch: {len(seeds)}, {len(certs)}")

    for idx, (c_list, k, l, p, q) in enumerate(seeds):
        w = 16 if 8 in c_list else 8
        G = [j ^ (j >> 1) for j in range(w)]
        M2 = [(G[j], G[(j + 1) % w]) for j in range(0, w, 2)]
        M1 = [(G[j], G[(j + 1) % w]) for j in range(1, w, 2)]
        col_set = set(c_list)
        for a, b in M1 + M2:
            check((a ^ b) in col_set, "Gray cap edge missing from Cay(E, cols)")
        used = {(min(a, b), max(a, b)) for a, b in M1 + M2}
        F2 = []
        for x in range(w):
            for s in c_list:
                y = x ^ s
                if x < y and (x, y) not in used:
                    F2.append((x, y))
        num_layers = k + l
        n = num_layers * w
        edges = []
        trans_bases = []
        tmap = {}
        if k >= 2:
            tmap[2] = len(trans_bases)
            trans_bases.append(2 * w)
        if l >= 2:
            tmap[k + 1] = len(trans_bases)
            trans_bases.append((k + 1) * w)

        def add_h(lay, elist, ic):
            tag = 10 * tmap[lay] + 3 if lay in tmap else 0
            b = lay * w
            for x, y in elist:
                edges.append((b + x, b + y, ic, tag))

        add_h(0, F2, 0)
        add_h(0, M2, 1)
        add_h(1, F2, 0)
        add_h(1, M1, 1)
        for lay in range(2, num_layers):
            add_h(lay, F2, 0)
            add_h(lay, M1, 1)
            add_h(lay, M2, 1)
        for x in range(w):
            edges.append((x, w + x, 1, 0))

        def add_m(la, lb, sh):
            tag = 0
            if lb in tmap:
                tag = 10 * tmap[lb] + 1
            elif la in tmap:
                tag = 10 * tmap[la] + 2
            ba, bb = la * w, lb * w
            for x in range(w):
                edges.append((ba + x, bb + (x ^ sh), 2, tag))

        arc1 = [0] + list(range(2, k + 1)) + [1]
        for i in range(k):
            add_m(arc1[i], arc1[i + 1], p if i == k - 1 else 0)
        arc2 = [0] + list(range(k + 1, k + l)) + [1]
        for i in range(l):
            add_m(arc2[i], arc2[i + 1], q if i == l - 1 else 0)

        verify_hamilton_and_trans(n, edges, certs[str(idx)], 3, trans_bases, w)
    return len(seeds)


def verify_e2_f4_4113():
    seeds = []
    for m_kind in (0, 1):
        chords = {(0, 1), (2, 3)} if m_kind == 0 else {(0, 2), (1, 3)}
        B = (0, 1, 0, 1) if m_kind == 0 else (1, 1, 1, 1)
        h = 1 if m_kind == 0 else 0
        d_maps = []
        for u in range(4):
            for sgn in (1, -1):
                d = [(u + sgn * v) % 4 for v in range(4)]
                mc = {(min(d[a], d[b]), max(d[a], d[b])) for a, b in chords}
                if mc == chords:
                    d_maps.append([d[a] if sgn == 1 else d[(a + 1) % 4] for a in range(4)])
        bit_maps = ((0, 1, 2, 3), (0, 2, 1, 3))

        def norm_z(z):
            zh = z[h]
            return tuple(z[a] ^ (zh if B[a] else 0) for a in range(4))

        for ks in product((1, 2, 3, 4), repeat=4):
            if sum(ks) < 5:
                continue
            z_ranges = [(0,) if a == h else (0, 1, 2, 3) for a in range(4)]
            for z in product(*z_ranges):
                if m_kind == 0 and ((ks[0] == 1 and z[0] == 0) or (ks[2] == 1 and z[2] == 0)):
                    continue
                cur = (ks, z)
                is_min = True
                for arc_img in d_maps:
                    nks = [0] * 4
                    nz0 = [0] * 4
                    for a in range(4):
                        nks[arc_img[a]] = ks[a]
                        nz0[arc_img[a]] = z[a]
                    nks_t = tuple(nks)
                    if nks_t > ks:
                        continue
                    for bm in bit_maps:
                        if (nks_t, norm_z(tuple(bm[v] for v in nz0))) < cur:
                            is_min = False
                            break
                    if not is_min:
                        break
                if is_min:
                    seeds.append((m_kind, ks, z))

    c_adj = sum(1 for x in seeds if x[0] == 0)
    c_crs = sum(1 for x in seeds if x[0] == 1)
    check(c_adj == 2706 and c_crs == 1407 and len(seeds) == 4113, f"F4 seed counts wrong: {c_adj}, {c_crs}")

    hex_lines = _read_text("certs_e2_f4_4113.txt").strip().splitlines()
    check(len(hex_lines) == 4113, f"F4 cert line count wrong: {len(hex_lines)}")

    for idx, ((m_kind, ks, ps), hstr) in enumerate(zip(seeds, hex_lines)):
        mtypes = ("U", "V", "U", "V") if m_kind == 0 else ("U", "U", "V", "V")
        chords = ((0, 1), (2, 3)) if m_kind == 0 else ((0, 2), (1, 3))
        N = sum(ks)
        pos_m = (0, ks[0], ks[0] + ks[1], ks[0] + ks[1] + ks[2])
        mkind = [" "] * N
        for i in range(4):
            mkind[pos_m[i]] = mtypes[i]
        n = 4 * N
        edges = []
        for r in range(4):
            sv, ln = pos_m[r], ks[r]
            for step in range(ln):
                va = (sv + step) % N
                vb = (sv + step + 1) % N
                sh = ps[r] if step == ln - 1 else 0
                for x in range(4):
                    edges.append((4 * va + x, 4 * vb + (x ^ sh), 0, 0))
        for v in range(N):
            b = 4 * v
            if mkind[v] == " ":
                edges.append((b + 0, b + 1, 1, 0))
                edges.append((b + 2, b + 3, 1, 0))
                edges.append((b + 0, b + 2, 1, 0))
                edges.append((b + 1, b + 3, 1, 0))
            elif mkind[v] == "U":
                edges.append((b + 0, b + 1, 1, 0))
                edges.append((b + 2, b + 3, 1, 0))
            else:
                edges.append((b + 0, b + 2, 1, 0))
                edges.append((b + 1, b + 3, 1, 0))
        for a, b in chords:
            va, vb = pos_m[a], pos_m[b]
            for x in range(4):
                edges.append((4 * va + x, 4 * vb + x, 1, 0))
        m = len(edges)
        check(len(hstr) * 4 >= m and len(hstr) * 4 < m + 4, f"F4 hex len bad at idx={idx}")
        cols = []
        for ch_i, ch in enumerate(hstr):
            nib = int(ch, 16)
            for bit in range(4):
                if ch_i * 4 + bit < m:
                    cols.append((nib >> bit) & 1)
        verify_hamilton_and_trans(n, edges, cols, 2, [], 0)
    return len(seeds)


def extend_tbl(add, n, v):
    sz = len(add)
    return tuple(
        tuple(
            (i // sz + j // sz) % n * sz
            + add[add[i % sz][j % sz]][v if i // sz + j // sz >= n else 0]
            for j in range(sz * n)
        )
        for i in range(sz * n)
    )


def inv_tbl(add, x):
    return add[x].index(0)


def labelled_cay(add, generators):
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
    check(len(order) == len(add), "non-generating Cayley table")
    return tuple(rows), number


def decorated_g(adj, perm):
    back = [0] * len(perm)
    for i, j in enumerate(perm):
        back[j] = i
    return tuple(tuple(sorted(row)) for row in adj), tuple(perm), tuple(back)


def refine_g(graph, colours):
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


def sig_g(graph):
    return refine_g(graph, (1,) + (0,) * (len(graph[0]) - 1))[1]


def iso_g(g, h):
    def match(left, right):
        left, sl = refine_g(g, left)
        right, sr = refine_g(h, right)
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
        for w_idx, c in enumerate(right):
            if c == left[v]:
                a, b = list(left), list(right)
                a[v] = b[w_idx] = max(left) + 1
                if match(tuple(a), tuple(b)):
                    return True
        return False

    start = (1,) + (0,) * (len(g[0]) - 1)
    return match(start, start)


def verify_e2_pass3_203():
    E4 = tuple(tuple(i ^ j for j in range(4)) for i in range(4))
    # Generate 134 arms
    arm_set = set()
    for v in (1, 3):
        add = extend_tbl(E4, 2, v)
        u = 2 if v == 1 else 1
        enc = {}
        for q in range(2):
            z = u if q else 0
            for h in range(4):
                enc[z] = h + 4 * q
                z = add[z][4]
        S = {1, 2, 4, inv_tbl(add, 4)}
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
            m = {z: g[z] for z in range(8) if all(g[add[x][z]] == add[g[x]][g[z]] for x in range(8))}
            if m not in maps:
                maps.append(m)
        for k, l in ((1, 2), (1, 3), (2, 2), (2, 3), (3, 3)):
            lengths = (1, k, l)
            for p, q in product(range(8), repeat=2):
                if max(p, q) < 4 or (k == 1 and p == 0):
                    continue
                shifts = (0, p, q)
                choices = []
                for perm in permutations(range(3)):
                    if tuple(lengths[i] for i in perm) != lengths:
                        continue
                    ref = inv_tbl(add, shifts[perm[0]])
                    shifts2 = [add[ref][shifts[i]] for i in perm[1:]]
                    for g in maps:
                        if all(z in g for z in shifts2):
                            choices.append(tuple(enc[g[z]] for z in shifts2))
                arm_set.add((v, k, l, *min(choices)))
    arms_sorted = sorted(arm_set)
    check(len(arms_sorted) == 134, f"pass3 arm count wrong: {len(arms_sorted)}")

    # Generate 69 stacks
    raw = []

    def emit(source, add, a, b, lengths, twists):
        for L, t in product(lengths, twists):
            if t:
                raw.append((source, add, a, b, L, t))

    for v in (1, 3):
        B = extend_tbl(E4, 2, v)
        a = 4
        for d in set(range(4)) - {0, v}:
            emit("inside", B, a, B[a][d], (2, 3), range(8))
        for d in range(1, 8):
            H = extend_tbl(B, 2, d)
            emit("prism", H, a, 8, (3,), range(8))
            emit("antipode", H, a, 8, (2,), range(8, 16))
    for v in range(4):
        H = extend_tbl(E4, 4, v)
        for d in (1, 2, 3):
            for r in range(4):
                emit("width4", H, 4, H[4][d], (3 if r % 2 == 0 else 2,), range(4 * r, 4 * r + 4))
    stack_map = {}
    cache = {}
    for source, add, a, b, L, t in raw:
        if len(add) == 8 and t < 4:
            continue
        key = (add, a, b)
        if key not in cache:
            maps = []
            for i, j in ((1, 2), (2, 1)):
                for c, d in ((a, b), (b, a)):
                    for x, y in product((c, inv_tbl(add, c)), (d, inv_tbl(add, d))):
                        maps.append(labelled_cay(add, (i, j, x, y)))
            cache[key] = maps
        canon = min((rows, min(nums[t], nums[inv_tbl(add, t)])) for rows, nums in cache[key])
        stack_map.setdefault((L, *canon), set()).add(source)

    xor_tbl = lambda nn: tuple(tuple(i ^ j for j in range(nn)) for i in range(nn))
    known = {}
    X16 = xor_tbl(16)
    for p, q in combinations(set(range(1, 16)) - {1, 2, 4, 8}, 2):
        S = (1, 2, 4, 8, p, q)
        adj = [[row[s] for s in S] for row in X16]
        for t in range(1, 16):
            gr = decorated_g(adj, [row[t] for row in X16])
            for L in (2, 3):
                bkt = known.setdefault((L, sig_g(gr)), [])
                if not any(iso_g(other, gr) for other in bkt):
                    bkt.append(gr)
    X8 = xor_tbl(8)
    for I in ((1, 2, 3, 4), (1, 2, 4, 7)):
        for v in range(1, 8):
            add = extend_tbl(X8, 2, v)
            S = (*I, 8, inv_tbl(add, 8))
            adj = [[row[s] for s in S] for row in add]
            for t in range(1, 16):
                L = 3 if t < 8 else 2
                gr = decorated_g(adj, [row[t] for row in add])
                bkt = known.setdefault((L, sig_g(gr)), [])
                if not any(iso_g(other, gr) for other in bkt):
                    bkt.append(gr)

    stacks_sorted = []
    for key in sorted(stack_map):
        L, rows, t = key
        if len(rows) == 8:
            continue
        adj = [set(out) for out in rows]
        for i, out in enumerate(rows):
            for j in out:
                adj[j].add(i)
        seen = {0: ()}
        queue = [0]
        for i in queue:
            for letter, j in enumerate(rows[i]):
                if j not in seen:
                    seen[j] = (*seen[i], letter)
                    queue.append(j)
        perm = []
        for i in range(len(rows)):
            cur = i
            for letter in seen[t]:
                cur = rows[cur][letter]
            perm.append(cur)
        gr = decorated_g(adj, perm)
        bkt = known.setdefault((L, sig_g(gr)), [])
        if not any(iso_g(other, gr) for other in bkt):
            bkt.append(gr)
            stacks_sorted.append(key)
    stacks_sorted.sort()
    check(len(stacks_sorted) == 69, f"pass3 stack count wrong: {len(stacks_sorted)}")

    certs = json.loads(_read_text("certs_e2_bounded_203.json"))
    check(len(certs["arm"]) == 134 and len(certs["stack"]) == 69, "pass3 cert counts wrong")

    # Verify all 134 arms
    gray4 = (0, 1, 3, 2)
    G8 = [j ^ (j >> 1) for j in range(8)]
    for i, (v, k, l, p_enc, q_enc) in enumerate(arms_sorted):
        add = extend_tbl(E4, 2, v)
        u = 2 if v == 1 else 1
        enc, dec = {}, {}
        for q in range(2):
            z = u if q else 0
            for h in range(4):
                enc[z] = h + 4 * q
                dec[h + 4 * q] = z
                z = add[z][4]
        from_bin = {}
        for z in range(8):
            e = enc[z]
            b0 = gray4[e % 4] + 4 * (e // 4)
            if v == 1:
                b = (2 if (b0 & 1) else 0) ^ (3 if (b0 & 2) else 0) ^ (4 if (b0 & 4) else 0)
            else:
                b = (4 if (b0 & 1) else 0) ^ (2 if (b0 & 2) else 0) ^ (1 if (b0 & 4) else 0)
            from_bin[b] = z
        M2 = [(from_bin[G8[j]], from_bin[G8[(j + 1) % 8]]) for j in range(0, 8, 2)]
        M1 = [(from_bin[G8[j]], from_bin[G8[(j + 1) % 8]]) for j in range(1, 8, 2)]
        S = {1, 2, 4, inv_tbl(add, 4)}
        all_e = {(min(x, add[x][d]), max(x, add[x][d])) for x in range(8) for d in S}
        used = {(min(a, b), max(a, b)) for a, b in M1 + M2}
        check(len(all_e) == 16 and used.issubset(all_e), "bad arm B8 Gray cap")
        F2 = sorted(all_e - used)
        p_raw, q_raw = dec[p_enc], dec[q_enc]
        w = 8
        num_layers = k + l
        n = num_layers * w
        edges = []
        trans_bases = []
        tmap = {}
        if k >= 2:
            tmap[2] = len(trans_bases)
            trans_bases.append(2 * w)
        if l >= 2:
            tmap[k + 1] = len(trans_bases)
            trans_bases.append((k + 1) * w)

        def add_h(lay, elist, ic):
            tag = 10 * tmap[lay] + 3 if lay in tmap else 0
            b = lay * w
            for x, y in elist:
                edges.append((b + x, b + y, ic, tag))

        add_h(0, F2, 0)
        add_h(0, M2, 1)
        add_h(1, F2, 0)
        add_h(1, M1, 1)
        for lay in range(2, num_layers):
            add_h(lay, F2, 0)
            add_h(lay, M1, 1)
            add_h(lay, M2, 1)
        for x in range(w):
            edges.append((x, w + x, 1, 0))

        def add_m(la, lb, sh):
            tag = 0
            if lb in tmap:
                tag = 10 * tmap[lb] + 1
            elif la in tmap:
                tag = 10 * tmap[la] + 2
            ba, bb = la * w, lb * w
            for x in range(w):
                edges.append((ba + x, bb + add[x][sh], 2, tag))

        arc1 = [0] + list(range(2, k + 1)) + [1]
        for step in range(k):
            add_m(arc1[step], arc1[step + 1], p_raw if step == k - 1 else 0)
        arc2 = [0] + list(range(k + 1, k + l)) + [1]
        for step in range(l):
            add_m(arc2[step], arc2[step + 1], q_raw if step == l - 1 else 0)

        verify_hamilton_and_trans(n, edges, certs["arm"][str(i)], 3, trans_bases, w)

    # Verify all 69 stacks
    for i, (L, rows, t) in enumerate(stacks_sorted):
        w = len(rows)
        n = L * w
        seen = {0: ()}
        queue = [0]
        for u in queue:
            for letter, j in enumerate(rows[u]):
                if j not in seen:
                    seen[j] = (*seen[u], letter)
                    queue.append(j)
        perm = []
        for u in range(w):
            cur = u
            for letter in seen[t]:
                cur = rows[cur][letter]
            perm.append(cur)
        edges = []
        for lay in range(L):
            tag = 3 if lay == 0 else 0
            b = lay * w
            for letter in (0, 1):
                for x in range(w):
                    y = rows[x][letter]
                    if x < y:
                        edges.append((b + x, b + y, 0, tag))
            for ci, letter in ((1, 2), (2, 3)):
                for x in range(w):
                    edges.append((b + x, b + rows[x][letter], ci, tag))
        for lay in range(L - 1):
            tag = 2 if lay == 0 else 0
            b0, b1 = lay * w, (lay + 1) * w
            for x in range(w):
                edges.append((b0 + x, b1 + x, 3, tag))
        blast = (L - 1) * w
        for x in range(w):
            edges.append((blast + x, perm[x], 3, 1))
        verify_hamilton_and_trans(n, edges, certs["stack"][str(i)], 4, [0], w)

    return len(arms_sorted), len(stacks_sorted)


class OddGroup:
    def __init__(self, shape):
        self.shape = shape
        self.n = 1
        self.strides = []
        for m in shape:
            self.strides.append(self.n)
            self.n *= m
        self.coords = [tuple(x // s % m for s, m in zip(self.strides, shape)) for x in range(self.n)]
        self.add = [
            [
                sum((a + b) % m * s for a, b, m, s in zip(self.coords[x], self.coords[y], shape, self.strides))
                for y in range(self.n)
            ]
            for x in range(self.n)
        ]
        self.neg = [row.index(0) for row in self.add]
        self.sign = [min(i, v) for i, v in enumerate(self.neg)]

    def span(self, gens):
        seen = {0}
        todo = [0]
        while todo:
            u = todo.pop()
            for s in gens:
                v = self.add[u][s]
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        return seen

    def canonical_triples(self):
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
        auts = []
        for gen in product(*possible):
            if len(self.span(gen)) != self.n:
                continue
            mapping = []
            for v in self.coords:
                y = 0
                for x, k in zip(gen, v):
                    y = self.add[y][powers[x][k]]
                mapping.append(self.sign[y])
            auts.append(mapping)
        seen = set()
        reps = sorted(set(self.sign[1:]))
        for m in combinations_with_replacement(reps, 3):
            if m in seen:
                continue
            for f in auts:
                seen.add(tuple(sorted(f[v] for v in m)))
            if len(self.span(m)) == self.n:
                yield m


def distinct_odd_factors(n):
    yield (n,)
    for a in range(3, n + 1, 2):
        if n % (a * a):
            continue
        yield (a, n // a)
        for b in range(a, n // a + 1, a):
            if n % (a * b * b) == 0:
                yield (a, b, n // (a * b))


def verify_odd_2725():
    expected = {}
    groups = {}
    for n in range(21, 76, 2):
        if all(n % d for d in range(3, isqrt(n) + 1, 2)):
            continue
        for shape in distinct_odd_factors(n):
            g = OddGroup(shape)
            groups[shape] = g
            for m in g.canonical_triples():
                if len(set(m)) == 1 and len(g.span(m[:1])) == n:
                    continue
                expected[(shape, m)] = g
    check(len(expected) == 2725, f"expected odd base count wrong: {len(expected)}")

    seen = set()
    lines = _read_text("witnesses_odd_bases_2725.jsonl").splitlines()
    for line_no, raw in enumerate(lines, 1):
        if not raw.strip():
            continue
        obj = json.loads(raw)
        shape = tuple(obj["shape"])
        marks = tuple(obj["steps"])
        tours = obj["tours"]
        runs = obj["runs"]
        key = (shape, marks)
        check(key in expected, f"unexpected odd base key at line {line_no}: {key}")
        check(key not in seen, f"duplicate odd base key at line {line_no}: {key}")
        seen.add(key)
        g = expected[key]
        check(len(marks) == 3 and len(tours) == 3 and len(runs) == 3, f"bad lengths at {key}")
        wanted = Counter(
            (min(x, g.add[x][s]), max(x, g.add[x][s])) for x in range(g.n) for s in marks
        )
        have = Counter(
            (min(x, y), max(x, y))
            for tour in tours
            for x, y in zip(tour, tour[1:] + tour[:1])
        )
        check(wanted == have, f"edge multiset mismatch at {key}")
        all_v = list(range(g.n))
        for tour, run in zip(tours, runs):
            check(sorted(tour) == all_v and len(run) >= 3, f"bad tour/run at {key}")
            k = tour.index(run[0])
            step = 1 if tour[(k + 1) % g.n] == run[1] else -1
            check(
                all(tour[(k + step * j) % g.n] == v for j, v in enumerate(run)),
                f"non-consecutive run at {key}",
            )
        check(runs[0][-1] == runs[1][0] and runs[1][-1] == runs[2][0], f"disconnected runs at {key}")
        check(sorted(runs[0] + runs[1][1:] + runs[2][1:]) == all_v, f"non-spanning runs at {key}")
    check(len(seen) == 2725, f"missing odd base witnesses: {2725 - len(seen)}")
    return len(seen)


def verify_orders_9_16_88():
    def abelian_groups(n):
        fac = {}
        m, d = n, 2
        while d * d <= m:
            while m % d == 0:
                fac[d] = fac.get(d, 0) + 1
                m //= d
            d += 1
        if m > 1:
            fac[m] = fac.get(m, 0) + 1

        def parts(k, mx=None):
            if mx is None:
                mx = k
            if k == 0:
                yield ()
                return
            for v in range(min(k, mx), 0, -1):
                for rest in parts(k - v, v):
                    yield (v,) + rest

        primes = sorted(fac)
        p_parts = [list(parts(fac[p])) for p in primes]
        groups = []
        for combo in product(*p_parts):
            r = max(len(pt) for pt in combo)
            inv = [1] * r
            for p, pt in zip(primes, combo):
                for i, e in enumerate(pt):
                    inv[r - 1 - i] *= p ** e
            groups.append(tuple(inv))
        return sorted(groups)

    recs = json.loads(_read_text("certs_orders_9_16_88.json"))
    rec_map = {(tuple(r["inv"]), frozenset(r["S"])): r for r in recs}
    check(len(recs) == 88 and len(rec_map) == 88, f"orders 9..16 cert count bad: {len(recs)}")

    covered = 0
    for n in range(9, 17):
        for inv in abelian_groups(n):
            elems = list(product(*(range(d) for d in inv)))
            pos = {e: i for i, e in enumerate(elems)}
            add = [
                [pos[tuple((a + b) % d for a, b, d in zip(x, y, inv))] for y in elems]
                for x in elems
            ]
            neg = [row.index(0) for row in add]
            ords = []
            for x in range(n):
                cur, k = x, 1
                while cur != 0:
                    cur = add[cur][x]
                    k += 1
                ords.append(k)
            cands = [[x for x in range(n) if d % ords[x] == 0] for d in inv]
            # Precompute small powers for fast automorphism table construction
            pows = []
            for x in range(n):
                row = [0]
                for _ in range(max(inv)):
                    row.append(add[row[-1]][x])
                pows.append(row)
            auts = []
            for imgs in product(*cands):
                mp = []
                for e in elems:
                    y = 0
                    for c_val, im in zip(e, imgs):
                        y = add[y][pows[im][c_val]]
                    mp.append(y)
                if len(set(mp)) == n:
                    auts.append(mp)

            invs = [x for x in range(1, n) if add[x][x] == 0]
            pairs = []
            seen_p = set()
            for x in range(1, n):
                if x in invs or x in seen_p:
                    continue
                nx = neg[x]
                seen_p.add(x)
                seen_p.add(nx)
                pairs.append((x, nx))
            seen_orb = set()
            for e_inv in (0, 2, 4, 6, 8):
                k_p = (8 - e_inv) // 2
                if e_inv > len(invs) or k_p > len(pairs):
                    continue
                for ci in combinations(invs, e_inv):
                    for cp in combinations(pairs, k_p):
                        S = frozenset(list(ci) + [u for p in cp for u in p])
                        if S in seen_orb:
                            continue
                        # Check connectedness
                        vis = {0}
                        q = [0]
                        for u in q:
                            for s in S:
                                v = add[u][s]
                                if v not in vis:
                                    vis.add(v)
                                    q.append(v)
                        if len(vis) != n:
                            continue
                        orb = {frozenset(g[x] for x in S) for g in auts}
                        seen_orb |= orb
                        # Find exact matching certificate in this orbit
                        hit = None
                        for rep in orb:
                            if (inv, rep) in rec_map:
                                hit = rec_map[(inv, rep)]
                                break
                        check(hit is not None, f"missing orbit cert for {inv} S={sorted(S)}")
                        S_hit = hit["S"]
                        tours = hit["tours"]
                        check(len(tours) == 4, f"bad tour count at {inv}")
                        wanted = Counter()
                        for x in range(n):
                            for s in S_hit:
                                y = add[x][s]
                                if x < y:
                                    wanted[(x, y)] += 1
                        have = Counter()
                        all_v = list(range(n))
                        for t in tours:
                            check(sorted(t) == all_v, f"non-Hamilton tour at {inv}")
                            for x, y in zip(t, t[1:] + t[:1]):
                                have[(min(x, y), max(x, y))] += 1
                        check(wanted == have, f"edge mismatch at {inv} S={S_hit}")
                        covered += 1
    check(covered == 88, f"covered orbit count wrong: {covered}")
    return covered


def main():
    o916_n = verify_orders_9_16_88()
    print(f"Orders 9..16 exhaustive automorphism orbits: {o916_n}/88 verified")

    e8_n, e6_n, e4e_n = verify_e8_e6_e4exc()
    print(f"e=8 direct: {e8_n}/24 verified (+ 11 product configs)")
    print(f"e=6 transverse: {e6_n}/98 verified")
    print(f"e=4 exceptional transverse: {e4e_n}/76 verified")

    e4g_n = verify_e4_gray225()
    print(f"e=4 ordinary Gray-cap transverse: {e4g_n}/225 verified")

    f4_n = verify_e2_f4_4113()
    print(f"e=2 Double Cut-and-Cap F_4: {f4_n}/4113 verified (2706 adj + 1407 cross)")

    arm_n, stk_n = verify_e2_pass3_203()
    print(f"e=2 bounded-fibre: {arm_n}/134 arms + {stk_n}/69 stacks = {arm_n + stk_n}/203 verified")

    odd_n = verify_odd_2725()
    print(f"Odd-order / all-4-odd-indices base witnesses: {odd_n}/2725 verified (0 outstanding)")

    total = o916_n + e8_n + e6_n + e4e_n + e4g_n + f4_n + arm_n + stk_n + odd_n
    print(f"ALL {total} FINITE CERTIFICATES STRICTLY VERIFIED (0 failures).")


if __name__ == "__main__":
    main()
