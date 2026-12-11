# Hamilton decompositions of eight-regular abelian Cayley graphs

Qian Peng and Peiwei Wu · December 12, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Repository](https://github.com/zxcipo753/alspach-conjecture-eight-regular-abelian-cayley-graphs) · [Read the paper](alspach_eight_regular_abelian_cayley.pdf) · [LaTeX source](alspach_eight_regular_abelian_cayley.tex) · [Companion theorem at valency six](https://doi.org/10.5281/zenodo.25073871)

Alspach's Research Problem 59 asks whether every connected even-valent Cayley graph on a finite abelian group admits a Hamilton decomposition. This paper treats valency eight. Its main results give sufficient conditions for the edges to partition into four spanning cycles and identify precise obstructions to several quotient constructions.

## Results

| Theorem | Scope |
| --- | --- |
| A | All connected simple presentations with 2, 4, 6 or 8 involutions in the connection set. |
| B | All odd-order groups. At either parity of the group order the same conclusion holds when all four ordinary directions generate cyclic subgroups of odd index. |
| C | All unit stacks, with any connected simple sextic circulant fibre and any period at least two. The seam adds a generator of the cyclic fibre group. This gives every connected simple eight-regular circulant of order at least nine having a generating jump. |
| D | Rotation bundles with three independently ordered exterior Hamilton cycles at widths 4, 6 and 8 and base order at least 13, or at any even width at least 28 and base order at least 199. Further bounds depend on the component parities. Subgroup joins, the three possible positive-outdegree shapes and rectangular re-rooting give additional even-order families. |

**Sextic dependencies.** Theorem B is independent of the companion preprint. For a singleton root the quotient has odd order. Distinct ordinary pairs give the published Westlund–Liu–Kreher theorem (2009), and §3 handles repeated pairs internally. At a comparable triple minimum the three inner generators give three natural tours of their common cyclic fibre. A unique singleton minimum of prime index gives two connected quartics by Bermond–Favaron–Mahéo (1989).

Theorem A invokes Peng and Wu (2026) for a simple even-order sextic quotient in the distinct-pair branch at two involutions and for simple even-order sextic factors in ordinary Cartesian products. These include the square times a sextic in the nine coloop cases at eight involutions and the zero-seam products in §4. Stong then decomposes the product. The two other flagged binary products have two quartic factors. Theorem C uses Peng and Wu for a general simple even-order sextic circulant fibre and when deleting a generating jump leaves a connected simple even-order sextic (index one). An octic circulant with two generating jumps already splits into two connected quartics. [Companion preprint](https://doi.org/10.5281/zenodo.25073871) · [Odd-order sextic theorem](https://doi.org/10.1016/j.disc.2009.03.043) · [Quartic theorem](https://doi.org/10.1016/0095-8956(89)90040-3)

The open regime has even group order, four ordinary directions, at least one even direction index, and no generating jump. Section 10 describes the presentations left by the positive results. It includes an infinite family on which all four directional quotients fail, unbounded subgroup configurations, small bases with unbounded even fibre width, and intermediate even widths 10 through 26. The thirty-vertex counterexample concerns arbitrary matching rings. The twenty small negative marking tests rule out specified spanning runs in sextic graphs that themselves have Hamilton decompositions.

The odd-index proof uses **32** marked bases of orders 9 and 15 and **2,725** further marked bases at the fifteen odd composite orders from 21 through 75. Each record lifts at every admissible fibre width by the three-run theorem. These catalogues complete the proof. The independent bounds of 15,552 on a direct enumeration of octic graphs and 5,049 for odd circulants give a second reduction.

## Replay

Run from the directory containing `verify_all.py`. The replay uses only the Python standard library. On Python 3.9 or later use the following commands. Both passed on CPython 3.13.5.

```sh
python3 -W error -I -B verify_all.py
python3 -O -W error -I -B verify_all.py
```

On Python 3.8, the driver reaches calls to `math.gcd` with more than two arguments and to `math.lcm`. Python 3.9 introduced both interfaces. The following shell function supplies those integer operations before loading the same driver. Both commands passed on CPython 3.8.10.

```sh
replay38() {
    python3 "$@" -W error -I -B - <<'PYTHON'
import math
import runpy
from functools import reduce
from math import gcd as gcd2

math.gcd = lambda *xs: reduce(gcd2, xs, 0)

def lcm2(a, b):
    return abs(a // gcd2(a, b) * b) if a and b else 0

math.lcm = lambda *xs: reduce(lcm2, xs, 1)
runpy.run_path("verify_all.py", run_name="__main__")
PYTHON
}
replay38
replay38 -O
```

A successful replay exits with status 0 and ends with `ALL VERIFICATION SUITES PASSED (0 failures).` The second command enables interpreter optimization. The tests raise explicit exceptions on failed checks, and both invocations exercise the same criteria. The default replay uses the bundled witnesses and requires no network connection or external search solver.

To typeset the paper, run the following command with Tectonic installed. Tectonic may fetch its TeX resources on first use.

```sh
tectonic alspach_eight_regular_abelian_cayley.tex
```

## Primary certificate catalogue

The first stage checks **7,552** positive certificate records. Some records specify graphs with marked layers or runs. Their counts include these markings and do not purport to count unlabelled graphs.

| File under `data/` | Verified records | Content |
| --- | ---: | --- |
| `certs_orders_9_16_88.json` | 88 | One four-tour decomposition per automorphism orbit, covering 7,034 labelled connection sets across all abelian group types of orders 9 through 16. |
| `seeds_manifest.json` and `certs_e8_e6_e4exc.json` | 24 + 98 + 76 | Direct binary decompositions, six-involution transverse stacks, and exceptional four-involution transverse stacks. The manifest has 35 binary configurations in ranks 5–7. Eleven are Cartesian products covered in the paper. Ranks 4 and 8 are handled separately. |
| `certs_e4_gray225.json` | 225 | Canonical ordinary four-involution residuals with Gray matching caps and the required transverse layers on the longer arms. |
| `certs_e2_f4_4113.txt` | 4,113 | Double cut-and-cap residuals, with 2,706 adjacent-chord and 1,407 crossing-chord representatives. |
| `certs_e2_bounded_203.json` | 203 | 134 three-arm residuals and 69 order-sixteen stacks. The four order-eight path-cover templates are checked separately. |
| `witnesses_odd_bases_2725.jsonl` | 2,725 | One marked sextic quotient per normalized group-and-step key, omitting tripled generating cycles covered by aligned orders. |

### Catalogue completeness

`verify_certificates.py` regenerates the expected binary orbits and compares canonical key sets with `data/seeds_manifest.json`. It rejects duplicate keys.

- **Eight involutions.** Binary relation codes with minimum distance at least three give 15, 14 and 6 orbits at ranks 5, 6 and 7. The checker reconstructs the relation code from the actual columns and compares it with the stored multiplicities. For every row it tests partitions of sizes 2+6 and 4+4 for complementary spans. Exactly 1, 6 and 4 product flags are true at the respective ranks. The other 24 rows have direct decomposition certificates.
- **Six involutions.** Regeneration gives 1, 4, 4 and 1 unmarked classes at ranks 3 through 6. The checker computes each column stabilizer, takes its orbits on nonzero twists, and compares the manifest with all 49 twist orbits at each of periods 2 and 3, giving 98 keys. Separately, `verify_auxiliary_certificates.py` checks the ten classes in its split table against the regenerated classes by exact set equality at every rank.
- **Four involutions, exceptional quotients.** For the two rank-three column classes and the rank-four basis class, the checker canonicalizes the nonzero doubled mark and its twist under the column stabilizer. At even period it also identifies a twist with its translate by the doubled mark. The manifest must contain exactly the 45 odd-period and 31 even-period canonical keys, giving 76 transverse records.

The odd-base counts, in order of increasing base size, are given below. The verifier regenerates the required key set, tests every record, and checks for duplicates and missing keys. The standalone `python3 verifiers/verify_odd_and_bundles.py --check-bases FILE` also exits with a nonzero status if any requested key is outstanding.

| Order | 21 | 25 | 27 | 33 | 35 | 39 | 45 | 49 | 51 | 55 | 57 | 63 | 65 | 69 | 75 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Records | 38 | 39 | 62 | 82 | 84 | 112 | 194 | 129 | 182 | 186 | 224 | 344 | 254 | 320 | 475 |

### Reading a witness

- **Four vertex tours.** An order-9–16 JSON object contains `n`, the invariant factors `inv`, the involution count `e`, the connection set `S` and four `tours`. Vertices index the lexicographic product of the coordinate ranges, with the last coordinate varying fastest. Each tour lists every vertex once, and its closing edge returns to the first vertex.
- **Edge colours.** The verifier reconstructs the ordered list of physical edge occurrences. Each integer in a colour list assigns the corresponding occurrence to a tour. Traversal checks both degree two and connectedness. At a marked transverse layer the incoming and outgoing interfaces are distinguished, and each monochromatic internal component must have one stub on either side.
- **Double cut-and-cap words.** Each text line encodes one residual two-colouring in the canonical order of the chord type, gap lengths and voltages. Read characters from the left and read the four bits in each hexadecimal character from least to most significant. The ordered edge list fixes the meaning of the bits.
- **Odd marked bases.** Each JSON line has `shape`, `steps`, `tours` and `runs`. Here the *first* invariant-factor coordinate varies fastest. A step can occur more than once. The three cyclic tours must exhaust the exact undirected edge multiplicities. Each run must consist of at least two consecutive tour edges in either orientation, and the three runs must concatenate into one spanning path.
- **Compact even-width certificates.** The archive is embedded in `verify_even_and_stacks.py`. A canonical key fixes the width, four cyclic gaps, chord pairing, three shifts and two parity bits. After Base85 and zlib decoding, a length-prefixed little-endian integer stores one cap-choice bit and a mixed-radix code for the residual two-colouring. The decoder uses the number of remaining permitted colour choices at each vertex. The replay verifies both residual circuits and the mixed interface in each gap that will be lengthened.

## Other finite checks

| Check | Extent |
| --- | --- |
| Sextic circulant fibres of orders 7–18 | 246 seven-position path certificates, with physical decompositions checked at periods two and three. |
| Even-period seam-step fibres | 57 exceptional small fibres at orders 19–54. The proof for larger fibres treats the presence and absence of the seam step separately. |
| Collision routings | Seven width-four omission witnesses, two unit-seam width-five witnesses, additional zero-seam words, four order-eight templates and Euclidean width-insertion traces at 530 twists. |
| Triple equal minimal subgroups | 9,637 odd and 21 even arithmetic cases, with a separate transverse template on nine vertices for the smallest exceptional fibre. |
| Small odd bases | 32 marked records at base orders 9 and 15, in addition to the 2,725 JSON lines. |
| Compact rotation bundles | 3,024 records at width 4, 9,420 at width 6 and 21,840 at width 8. The 34,284 records include fourteen refined width-six records replacing two coarse keys. |
| Subgroup and marking checks | 13 rooted quotient types with prime lifts, 10 doubly transverse rectangular grids, 8 exceptional order-eight markings, and 39 positive and 20 exhaustive negative small-run tests. |

For the small-marking census, `verify_even_and_stacks.py` regenerates the 59 relation keys with `base_keys(9,12)`. It checks that the 39 positive and 20 negative lists each have distinct keys, are disjoint, and have union equal to that generated set. For the complete bipartite graph $K_{6,6}$ the stored `0` flags the specialized path-symmetry test. The test fixes a spanning path and checks the long run against all 43,200 unoriented Hamilton tours. It does not count the graph’s Hamilton decompositions.

## Verifier layout

| Module under `verifiers/` | Role |
| --- | --- |
| `verify_certificates.py` | The primary file catalogue, group and orbit enumeration, edge multiplicities, transverse layers, odd marked paths. |
| `verify_obstructions.py` | The 30-vertex matching ring, representative quartic obstructions, and sample members of the infinite negative-root family. |
| `verify_auxiliary_certificates.py` | Seven-position unit-stack paths, short omission words and the six-involution split table. |
| `verify_collision_and_e2.py` | Collision switches, width and period insertions, order-eight path covers, triple-minimum arithmetic and physical bundle traces. |
| `verify_odd_and_bundles.py` | Odd-order base requests and witnesses, order ceilings, rotation schedules, and even-period seam-step stacks. |
| `verify_even_and_stacks.py` | Unit-stack matching tests, subgroup constructions, compact even-width records, and exhaustive decisions on the small spanning markings. |
| `verify_collision_seeds.py` | Companion enumeration of the bounded-fibre requests. The master checker regenerates these requests before checking their colours. |

The mathematical arguments for passing to unbounded group orders, widths and periods are in the paper. Physical decompositions at selected parameters test instances of these constructions. The finite catalogues with exhaustive coverage are identified in the tables above.

