# Hamilton decompositions of eight-regular abelian Cayley graphs

Qian Peng and Peiwei Wu · December 13, 2026

Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Repository](https://github.com/zxcipo753/alspach-conjecture-eight-regular-abelian-cayley-graphs) · [Read the paper](alspach_eight_regular_abelian_cayley.pdf) · [LaTeX source](alspach_eight_regular_abelian_cayley.tex) · [Lean 4 formalization](lean/) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25099214) · [Companion theorem at valency six](https://doi.org/10.5281/zenodo.25073871)

> **Quadruple-Kernel Lean 4 + Rust `nanoda_bin` Verified (`4/4` PASS):** Machine-checked core local-surgery lemmas, literature-only reductions, and modular top-level proof assemblies for the `Alspach8Reg` package in Lean 4.35.0 + Mathlib under [`lean/`](lean/) (`87` files, `12,782` lines, `0 sorry`, `0` custom axioms, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, `13/13` audit targets including `3` native Mathlib `rfl` Spec-Gates and `verified_bundle`, independently verified across `lake --wfail build Alspach8Reg` (`7.66s`), `leanchecker --from-export` (`37.05s`), `leanchecker-paranoid --from-export` (`47.39s`), and Rust `nanoda_bin` checking `20,035` declarations in `7.45s` with `0` errors). The remaining geometric routing schedules, unbounded analytic reductions, and finite-catalogue discharges isolated in `Alspach8RegFiniteCerts`, `Grid.Remaining`, `RotationRouting`, `StackRouting`, `PoolRouting`, and `OcticReduction` remain proved in the manuscript and checked by the Python verification suite (`verify_all.py`).

**Every connected simple eight-regular Cayley graph on a finite abelian group decomposes into four Hamilton cycles.** This resolves the valency-eight case of [Alspach’s 1984 Research Problem 59](https://doi.org/10.1016/0012-365X(84)90041-4). The proof is computer-assisted. The manuscript gives the reductions and the constructions for unbounded groups. The repository contains the finite certificates and the programs that check them.

## Results

An ordinary direction is an inverse pair $\{\pm s\}$ with $2s\ne0$. Its index is $[A:\langle s\rangle]$. In a labelled list, repeated directions contribute separate edge copies.

| Result | Hypotheses | Conclusion |
| --- | --- | --- |
| Theorem A | A finite abelian group with an inverse-closed generating set of eight nonzero elements. Involutions are allowed. | Four Hamilton cycles partition the edges. |
| Theorem B | A connected simple ten-regular Cayley graph on a finite abelian group of order prime to three, with five ordinary directions of odd index. This includes every connected simple ten-regular abelian Cayley graph of order coprime to six. | Five Hamilton cycles partition the edges. |
| Four labelled directions | A generating list of four ordinary directions on a finite abelian group of order coprime to six. | Four Hamilton cycles, allowing labelled repetitions. |
| Theorem C | A generating list of $k\ge4$ ordinary directions on a finite abelian group. Every prime divisor $p$ of its order satisfies $p\ge9(k-2)+1$. | A decomposition of the $2k$-regular multigraph into $k$ Hamilton cycles, allowing labelled repetitions. |

The inputs for connected simple Cayley graphs are the quartic results of [Bermond, Favaron and Mahéo](https://doi.org/10.1016/0095-8956(89)90040-3), [Fan, Lick and Liu](https://doi.org/10.1016/0012-365X(95)00035-U) and [Alspach, Bryant and Dyer](https://doi.org/10.1016/j.disc.2011.06.003), the [odd-order sextic theorem](https://doi.org/10.1016/j.disc.2009.03.043), and [Peng and Wu’s archived sextic theorem](https://doi.org/10.5281/zenodo.25073871) at even order. [Stong’s product theorem](https://doi.org/10.1016/0012-365X(91)90354-5) applies to the specified simple Cartesian products. The odd-index octic argument is independent of the even-order sextic preprint.

## How the proof fits together

- Sections 2–8 treat labelled quotients, repeated pairs, involutions, unit stacks, odd direction indices and compact even widths.
- Sections 9–12 repair disconnected quartic rings, join two or four sheets, establish large-base lifts and cover all group types through order 64.
- Section 13 lifts a decomposable labelled sextic at index at least eight under the stated projection hypotheses. A short initial run joins the circuits of each exterior order. Pairs of switches separated along that order complete the joins.
- Sections 14–17 handle the remaining octics. The intersection of four cyclic subgroups preserves the coset spaces indexing the circuits. The proof uses translations of square trades in this kernel, three tours of a whole layer, and a two-column construction.
- Sections 18–21 prove the higher-valency results, explain obstructions to particular quotient and lifting tests, and distinguish exhaustive checks from sample traces. Unrestricted valency ten remains open here.

## Lean 4 formalization and quadruple-kernel verification

The [`lean/`](lean/) directory contains the Lean 4.35.0 + Mathlib formalization package `Alspach8Reg` (`87` `.lean` files, `12,782` lines). Its scope distinguishes unconditionally / literature-only machine-checked theorems from explicitly isolated geometric routing and finite-catalogue interfaces:

- **Unconditional & literature-only formalized theorems:**
  - Unconditional core surgery and obstruction results: `Alspach8Reg.sign_test` (Lemma 2.1), `Alspach8Reg.three_strands` (Lemma 2.2), `Alspach8Reg.capping_and_insertion` (Lemma 2.3), and the order-four parity obstruction `Alspach8Reg.order_four_obstruction`.
  - Literature-only structural theorems (depending only on the stated classical hypotheses `BFM89Hypothesis`, `WLK09Hypothesis`, `Stong91Hypothesis`): `Alspach8Reg.quartic_quotient_classification` (labelled quartic quotient classification), `Alspach8Reg.odd_collision_from_grids` (odd-order labelled collision quotient theorem), and `Alspach8Reg.eight_involutions_extremal_ranks` (ranks $4$ and $8$ with eight involutions).
- **Modular top-level assemblies, native `rfl` Spec-Gates, and isolated interfaces:**
  - Top-level assemblies: `Alspach8Reg.collision_quotient_theorem`, `Alspach8Reg.large_base_rotation_lift`, `Alspach8Reg.alspach_higher_even_valencies`, and `Alspach8Reg.alspach_eight_regular_from_inputs`, together with three native Mathlib `rfl` specification gates (`Alspach8Reg.Audit.spec_gate_alspach_eight_regular`, `Alspach8Reg.Audit.spec_gate_alspach_higher_even_valencies`, `Alspach8Reg.Audit.spec_gate_collision_quotient`) and their conjunction `Alspach8Reg.Audit.verified_bundle`.
  - Explicitly isolated interfaces whose remaining geometric constructions, unbounded analytic reductions, and finite-catalogue certificates remain prose-proved in the manuscript and verified by `verify_all.py`: `Alspach8RegFiniteCerts` (bounded order/catalogue consequences), `Grid.Remaining` (short twisted grids of periods $2$--$5$ at widths $w\ge 6$), `RotationRouting`, `StackRouting`, `PoolRouting` (remaining geometric rotation-bundle and stack routing schedules), and `OcticReduction` (unbounded analytic reductions to the catalogues).

All `13/13` audited targets passed four independent kernels with `0 sorry`, `0` custom axioms, `0 native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **Lean 4.35.0** (`cd lean && lake --wfail build Alspach8Reg`) — `0` errors, `0` warnings (`7.66s`, [`lean/axioms_report.txt`](lean/axioms_report.txt)).
2. **`leanchecker --from-export`** — `PASS` in `37.05s` ([`lean/lean_audit_report.json`](lean/lean_audit_report.json)).
3. **`leanchecker-paranoid --from-export`** — `PASS` in `47.39s` ([`lean/lean_audit_report.json`](lean/lean_audit_report.json)).
4. **Rust `nanoda_bin`** — `PASS` in `7.45s` (`Checked 20035 declarations with no errors`, [`lean/nanoda_report.txt`](lean/nanoda_report.txt)).

The compressed proof export archive `alspach_8reg_export.ndjson.gz` (`17,062,278` bytes; compressed SHA-256 `b40d7de7590a5012eafacfd8ae4f1ae395f4f5cd2354a0c2e320589869c74032`; uncompressed NDJSON SHA-256 `7a76c9f6a7beaf4901a5723d7e14634db8e87b4bbd29c2b39bfd5a0eddc06455`) is distributed as a release asset on GitHub and Zenodo.

To run the static Lean source hygiene audit from the repository root:

```sh
python3 lean/check_lean.py --static-only
```

To replay the full Lean 4 build and quadruple-kernel audit (requires Lean 4.35.0, `leanexport`, `leanchecker`, `leanchecker-paranoid`, and Rust `nanoda_bin`):

```sh
cd lean
lake --wfail build Alspach8Reg
python3 check_lean.py --fresh
```

## Replay

Run from the directory containing `verify_all.py`. The replay uses only the Python standard library. On Python 3.9 or later use the following commands. Both passed on CPython 3.13.5.

```sh
python3 -W error -I -B verify_all.py
python3 -O -W error -I -B verify_all.py
```

On Python 3.8, the driver reaches calls to `math.gcd` with more than two arguments and to `math.lcm`. Python 3.9 introduced both interfaces. The following shell function supplies those integer operations before loading the same driver. Both commands passed on CPython 3.8.10.

```sh
replay_alspach_python38() {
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
replay_alspach_python38
replay_alspach_python38 -O
```

A successful replay exits with status 0 and ends with `ALL VERIFICATION SUITES PASSED (0 failures).` The second command enables interpreter optimization. The tests raise explicit exceptions on failed checks, and both invocations exercise the same criteria. The default replay uses the bundled witnesses and requires no network connection or external search solver.

To typeset the paper, run the following command with Tectonic installed. Tectonic may fetch its TeX resources on first use.

```sh
tectonic alspach_eight_regular_abelian_cayley.tex
```

## Certificate files

The table covers every file in `data/`. Counts include markings. The primary suite checks 7,552 positive records. The manifest describes the required keys, and several later suites revisit the same records.

| File | Records | What is checked |
| --- | ---: | --- |
| `certs_orders_9_16_88.json` | 88 | Four tours per orbit, covering 7,034 labelled sets of orders 9–16. |
| `seeds_manifest.json` | 35 + 98 + 76 | Binary orbits, twist representatives and product flags. |
| `certs_e8_e6_e4exc.json` | 24 + 98 + 76 | Direct binary decompositions and transverse stacks with six or four involutions. Eleven other binary cases are products. |
| `certs_e4_gray225.json` | 225 | Four-involution residuals with Gray matching caps. |
| `certs_e2_f4_4113.txt` | 4,113 | Double cut-and-cap residuals, comprising 2,706 adjacent and 1,407 crossing representatives. |
| `certs_e2_bounded_203.json` | 203 | 134 three-arm residuals and 69 order-sixteen stacks. |
| `witnesses_odd_bases_2725.jsonl` | 2,725 | Marked sextic quotients at fifteen odd composite orders from 21 to 75. |
| `orders.jsonl.gz` | 13,086 | Three quotient tours with 13,029 separated-pair schedules, 35 spanning-run records and 22 short-base tests. |
| `schedules.jsonl` | 285 | 118 direct, 87 odd-period and 80 even-period markings, including kernel bounds and switch lists. |
| `seeds.txt.gz` | 16,941 | 1,021 direct colourings, 12,235 odd-period and 3,685 even-period certificates. |
| `ten.bin.gz` | 47,848 | Four quotient orders, checked through their closing edges, with a spanning tree and switch instructions. Includes 13 chained initial runs. |

### Coverage of the finite reductions

The group census checks 39,909 presentations. It covers all 106 abelian group types of orders 9–64, all elementary abelian 2-groups, and all groups $C_4\oplus C_2^r$ that can support a connected simple octic. Subgroup-lattice subtraction independently counts 2,302,977 generating connection sets in the directly enumerated part. The binary basis normalizations are counted separately.

The three-entry quotient census at orders 6–76 enumerates 123 groups, 1,730 subgroups and 299,149 generating multisets. There are 1,401 reduced markings with a zero, 1,383 with an involutory image and no zero, 71 tripled pairs, 26 negative collisions and 13,086 other ordinary markings. The lift requests omit five ordinary markings below order eight and include five tripled pairs at orders 8–12.

The common-kernel reduction starts from 277 direct candidates and 618 layer candidates. The checker regenerates the ordered list of surviving records before reading their schedules.

| Family | Original circuits | Whole layers | Digons | Smaller kernels |
| --- | ---: | ---: | ---: | ---: |
| Direct | 112 | 5 | 1 | 456 |
| Odd period | 43 | 44 | 0 | 12,235 |
| Even period | 61 | 19 | 0 | 3,685 |
| Total | 216 | 68 | 1 | 16,376 |

The 565 additional order-66 graphs give the full 16,941 physical certificates. For a layer, the checker verifies a decomposition at period 3 or 4, the inner colouring and two matchings. It checks that their union consists of disjoint even paths and traces the insertion of two layers. The inverse port bijections in Section 17 prove that further pairs of layers preserve the exterior tour.

At valency ten the four-order certificates cover the following composite quotient orders coprime to six. A quadruple consisting of a single repeated generating pair has a direct spanning-path construction.

| Order | 25 | 35 | 49 | 55 | 65 | 77 | 85 | 91 | 95 | 115 | 119 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Records | 150 | 418 | 865 | 1,391 | 2,221 | 3,406 | 4,706 | 5,446 | 6,439 | 11,132 | 11,674 |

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
| `verify_extensions.py` | Two-ring and sheet tests, small stacks, the full order census and its independent subgroup counts. The driver enables `--medium`. |
| `verify_closure.py` | The three- and four-order catalogues, symbolic schedules, common-kernel extensions, physical certificates and remaining stack tests. |
| `__init__.py` | Package initialization. |

The driver runs seven suites. The second combines the obstruction and auxiliary modules. The fourth runs the odd-base checker both to generate the requests and to validate the supplied witnesses.

### Scope of verification

- The finite checks include 326 index-three nested presentations and 15,783 two- or four-sheet presentations. For stacks they include 733 disjoint-path and 24 alternating-path cases, 105 products, 964 intermediate counts, 211 unit cases at widths 16 and 25, seven at width seven and the mixed width-five port cover. The width-20 paths are displayed explicitly in Section 18.
- `trace_bundle` exercises 195 three-order and 45 four-order lifts. `trace_schedule` constructs a split extension by $C_{29}$ for each of the 216 circuit schedules. Other examples include 4,620 rotation rings, 34,536 nested and 7,760 antipodal modifications, 1,377 cube lifts, 660 prism templates, 196 even-root bundles and 38 + 12 long stacks.
- Seeded searches propose some of the finite witnesses. Only explicit checks of the resulting partitions establish those cases. The sign and strand identities, literature-only quartic/odd-collision/extremal-rank reductions, and modular top-level proof assemblies are machine-checked in [`lean/`](lean/); the remaining geometric routing schedules, unbounded analytic reductions, and finite-catalogue discharges isolated in the Lean interfaces are proved in the manuscript and verified by `verify_all.py`.
