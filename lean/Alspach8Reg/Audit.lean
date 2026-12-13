module

public import Alspach8Reg.Main

@[expose] public section

namespace Alspach8Reg.Audit

/-- The unsigned edge relation is expanded at the disjointness and
coverage clauses. Each individual tour also satisfies the adjacency test. -/
theorem spec_gate_alspach_eight_regular :
    SpecGate.alspach_eight_regular =
      (∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : SimpleCayley A 8),
        ∃ (hn : 3 ≤ Fintype.card A) (t : Fin 4 → Fin (Fintype.card A) → A),
          (∀ c, IsSimpleHamiltonCycle (fun x y => ∃ j, x + S.gens j = y) (t c)) ∧
          (∀ c d, c ≠ d → ∀ i j,
            ¬ ((t c i = t d j ∧ t c (cycNext (by omega) i) = t d (cycNext (by omega) j)) ∨
              (t c i = t d (cycNext (by omega) j) ∧ t c (cycNext (by omega) i) = t d j))) ∧
          ∀ x y, (∃ j, x + S.gens j = y) → ∃ c i,
            (x = t c i ∧ y = t c (cycNext (by omega) i)) ∨
            (x = t c (cycNext (by omega) i) ∧ y = t c i)) := rfl

/-- Both endpoint orders refer to the same edge ID, consisting of a
direction label and its positive tail. The label is retained for repetitions. -/
theorem spec_gate_alspach_higher_even_valencies :
    SpecGate.alspach_higher_even_valencies =
      (∀ k : ℕ, 4 ≤ k →
        ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A],
          (∀ p : ℕ, Nat.Prime p → p ∣ Fintype.card A → 9 * (k - 2) + 1 ≤ p) →
          ∀ L : LabelledOrdinaryCayley A k,
            ∃ (hn : 2 ≤ Fintype.card A) (v : Fin k → Fin (Fintype.card A) → A)
              (e : Fin k → Fin (Fintype.card A) → Fin k × A),
              (∀ c, Function.Bijective (v c)) ∧
              Function.Bijective (fun p : Fin k × Fin (Fintype.card A) => e p.1 p.2) ∧
              ∀ c i,
                (v c i = (e c i).2 ∧
                  v c (cycNext (by omega) i) = (e c i).2 + L.dirs (e c i).1) ∨
                (v c i = (e c i).2 + L.dirs (e c i).1 ∧
                  v c (cycNext (by omega) i) = (e c i).2)) := rfl

/-- The exception names three distinct label indices. Its period is the
index of the repeated direction and the return exponent lies in [0,4). -/
theorem spec_gate_collision_quotient :
    SpecGate.collision_quotient =
      (∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
        (L : LabelledOrdinaryCayley A 3),
        ¬ (∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
           (L.dirs i = L.dirs j ∨ L.dirs i = -L.dirs j) ∧ addOrderOf (L.dirs i) = 4 ∧
           ∃ m r : ℕ, m = Fintype.card A / addOrderOf (L.dirs i) ∧ 3 ≤ m ∧ r < 4 ∧
             m • L.dirs l = r • L.dirs i ∧ m % 2 ≠ r % 2) →
        ∃ (hn : 2 ≤ Fintype.card A) (v : Fin 3 → Fin (Fintype.card A) → A)
          (e : Fin 3 → Fin (Fintype.card A) → Fin 3 × A),
          (∀ c, Function.Bijective (v c)) ∧
          Function.Bijective (fun p : Fin 3 × Fin (Fintype.card A) => e p.1 p.2) ∧
          ∀ c i,
            (v c i = (e c i).2 ∧
              v c (cycNext (by omega) i) = (e c i).2 + L.dirs (e c i).1) ∨
            (v c i = (e c i).2 + L.dirs (e c i).1 ∧
              v c (cycNext (by omega) i) = (e c i).2)) := rfl

/-- Dependencies of the nine statements, recorded separately.

The short twisted grids in `Grid.Remaining` still range over unbounded widths.
The odd-order corollary `odd_collision_from_grids` avoids this input.
`RotationRouting` supplies the remaining large-base constructions.
The higher-valency induction uses `StackRouting` and `PoolRouting` from
length four onward. It uses no finite catalogues or even sextic input.

The octic statement has a separate `OcticReduction` hypothesis in addition
to the bounded witness consequences in `Alspach8RegFiniteCerts`. -/
theorem verified_bundle :
    SignTest ∧ ThreeStrands ∧ CappingAndInsertion ∧
    (BFM89Hypothesis → QuarticClassification) ∧
    (BFM89Hypothesis → WLK09Hypothesis → PW26SexticHypothesis →
      Grid.Remaining → SpecGate.collision_quotient) ∧
    (RotationRouting → LargeBase) ∧
    (BFM89Hypothesis → WLK09Hypothesis → Stong91Hypothesis → StackRouting →
      PoolRouting → SpecGate.alspach_higher_even_valencies) ∧
    (BFM89Hypothesis → Stong91Hypothesis → ExtremalRanks) ∧
    (BFM89Hypothesis → WLK09Hypothesis → PW26SexticHypothesis → Stong91Hypothesis →
      Alspach8RegFiniteCerts → Grid.Remaining →
      RotationRouting → OcticReduction → SpecGate.alspach_eight_regular) :=
  ⟨sign_test, three_strands, capping_and_insertion,
    quartic_quotient_classification, collision_quotient_theorem,
    large_base_rotation_lift, alspach_higher_even_valencies,
    eight_involutions_extremal_ranks, alspach_eight_regular_from_inputs⟩

end Alspach8Reg.Audit

#print axioms Alspach8Reg.sign_test
#print axioms Alspach8Reg.three_strands
#print axioms Alspach8Reg.capping_and_insertion
#print axioms Alspach8Reg.quartic_quotient_classification
#print axioms Alspach8Reg.collision_quotient_theorem
#print axioms Alspach8Reg.large_base_rotation_lift
#print axioms Alspach8Reg.alspach_higher_even_valencies
#print axioms Alspach8Reg.eight_involutions_extremal_ranks
#print axioms Alspach8Reg.alspach_eight_regular_from_inputs
#print axioms Alspach8Reg.Audit.spec_gate_alspach_eight_regular
#print axioms Alspach8Reg.Audit.spec_gate_alspach_higher_even_valencies
#print axioms Alspach8Reg.Audit.spec_gate_collision_quotient
#print axioms Alspach8Reg.Audit.verified_bundle
