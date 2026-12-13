"""Unified pure-stdlib, zero-assert, zero-float verification suite.

Replays every finite certificate, analytic construction trace, group census,
and structural obstruction check accompanying:
  Qian Peng and Peiwei Wu,
  "Hamilton decompositions of eight-regular abelian Cayley graphs" (2026).

Usage:
  python3 -W error -I -B verify_all.py
  python3 -O -W error -I -B verify_all.py
"""

import os
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

from verifiers import verify_auxiliary_certificates
from verifiers import verify_certificates
from verifiers import verify_closure
from verifiers import verify_collision_and_e2
from verifiers import verify_even_and_stacks
from verifiers import verify_extensions
from verifiers import verify_obstructions
from verifiers import verify_odd_and_bundles


def main():
    print("=== 1. Master Finite Certificate Suite (7,552 certificates) ===")
    verify_certificates.main()

    print("\n=== 2. Structural Obstructions & Auxiliary Finite Witnesses ===")
    verify_obstructions.main()
    verify_auxiliary_certificates.main()

    print("\n=== 3. Two-Involution Collision, Euclidean Twists & Odd-Width Bundles ===")
    verify_collision_and_e2.main()

    print("\n=== 4. Odd-Order Reduction, Rotation Bundles & Seam-Step Stacks ===")
    verify_odd_and_bundles.main([])
    witness_path = os.path.join(ROOT, "data", "witnesses_odd_bases_2725.jsonl")
    verify_odd_and_bundles.main(["--check-bases", witness_path])

    print("\n=== 5. Unit Stacks, Even-Order Shapes & Compact Width-4/6/8 Catalogues (34,284 certs) ===")
    verify_even_and_stacks.main([])

    print("\n=== 6. Two-Ring, Two-/Four-Sheet, Small Stack Checks & Complete Order<=64 Census ===")
    verify_extensions.main(["--medium"])

    print("\n=== 7. Full Eight-Regular Closure, Degree-10 Four-Order Lifts & Physical Seeds ===")
    verify_closure.main()

    print("\nALL VERIFICATION SUITES PASSED (0 failures).")


if __name__ == "__main__":
    main()
