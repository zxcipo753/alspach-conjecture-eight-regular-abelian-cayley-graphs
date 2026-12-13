module

public import Alspach8Reg.LargeBaseLift
public import Alspach8Reg.Stacks
public import Alspach8Reg.Distribution
public import Alspach8Reg.TwistedCollision

@[expose] public section

namespace Alspach8Reg

def InductionClaim (k : ℕ) :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A],
    Rough (Fintype.card A) (max k 4) → ∀ L : LabelledOrdinaryCayley A k,
      HasLabelledKHamiltonDecomp A k L

theorem composite_step (st : Stong91Hypothesis)
    (stR : StackRouting) (pools : PoolRouting)
    {k : ℕ} (hk : 4 ≤ k) (ih : ∀ b < k, 0 < b → InductionClaim b)
    {A : Type} [AddCommGroup A] [Fintype A] (h : Rough (Fintype.card A) k)
    (L : LabelledOrdinaryCayley A k) (i : Fin k) (minimum : Minimum L i)
    (hc : Composite (dirIndex (L.dirs i))) : HasLabelledKHamiltonDecomp A k L := by
  classical
  obtain ⟨Q, grp, ft, ⟨π⟩⟩ := project (L.dirs i)
  let _ : AddCommGroup Q := grp
  let _ : Fintype Q := ft
  have hq : Rough (Fintype.card Q) k := by rw [π.card]; exact h.index _
  obtain ⟨b, hb, lt, ⟨E⟩⟩ := make_exterior L i π hc.1 hk hq
  by_cases one : b = 1
  · subst b
    have out : OneOutside L i := by
      refine ⟨E.label 0, ?_, ?_⟩
      · intro g
        apply ordinary_ne_zero (E.projected.dirs_not_two_torsion 0)
        rw [E.value, (π.zero _).mpr g]
      · intro j hj
        by_contra bad
        obtain ⟨a, ha⟩ := E.covers j (fun he => bad ((π.zero _).mp he))
        exact hj (ha.symm.trans (congrArg E.label (Subsingleton.elim a 0)))
    exact stack_solve st stR pools hk (by rw [max_eq_left hk]; exact h) L i minimum out
  have comp : Composite (Fintype.card Q) := by rw [π.card]; exact hc
  have smaller := ih b lt hb Q (hq.inherit (dvd_refl _) (by omega)) E.projected
  have hn : 3 ≤ Fintype.card Q := by have := hq.lower comp.1; omega
  have sub (t : ℕ) (ht : 0 < t) (hs : t < k) : Moves.Solves A t := by
    intro G J
    exact ih t hs ht A (h.inherit (dvd_refl _) (by omega)) J
  refine E.distribute (by omega) lt minimum hn smaller sub ?_
  intro d hd hdk
  have w := h.width (L.dirs_not_two_torsion i)
  have ow := (h.inherit (addOrderOf_dvd_card (x := L.dirs i)) (le_refl k)).odd hk
  exact lem_pools pools hd (by omega) ow (hq.odd hk)
    (composite_pool hk hd hdk w ow (hq.square comp))

/-- At length three the odd-order collision argument uses only the
quartic and odd sextic inputs. The routing hypotheses enter at length four. -/
theorem higher_induction (bfm : BFM89Hypothesis) (wlk : WLK09Hypothesis)
    (st : Stong91Hypothesis) (stR : StackRouting) (pools : PoolRouting)
    (k : ℕ) (hk : 0 < k) : InductionClaim k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A _ _ _ bound L
    by_cases small : k < 4
    · interval_cases k
      · exact one_direction L
      · exact quartic_ordinary bfm L
      · exact odd_collision_from_grids bfm wlk A (bound.odd (by decide)) L
    have four : 4 ≤ k := by omega
    rw [max_eq_left four] at bound
    by_cases all : ∀ i, ¬ Generates (L.dirs i) → Nat.Prime (dirIndex (L.dirs i))
    · rcases prime_alternatives four L all with gen | pairs | ⟨i, pi, one⟩
      · exact natural_tours L hk gen
      · exact solve_two_pairs bfm four L pairs
          (ih (k - 2) (by omega) (by omega) A (bound.inherit (dvd_refl _) (by omega)))
      · exact stack_solve st stR pools four (by rw [max_eq_left four]; exact bound)
          L i (minimum_of_prime_indices L all i pi) one
    · obtain ⟨i, hc, hm⟩ := minimum_composite L all
      exact composite_step st stR pools four ih bound L i hm hc

theorem alspach_higher_even_valencies (bfm : BFM89Hypothesis) (wlk : WLK09Hypothesis)
    (st : Stong91Hypothesis) (stR : StackRouting) (pools : PoolRouting) :
    SpecGate.alspach_higher_even_valencies := by
  intro k hk A _ _ _ h
  apply higher_induction bfm wlk st stR pools k (by omega) A
  rw [max_eq_left hk]
  exact h

/-- The inverse-closed simple formulation under the same prime bound.
Ordinary representatives exist because there is no nonzero involution. -/
theorem higher_simple (higher : SpecGate.alspach_higher_even_valencies)
    (k : ℕ) (hk : 4 ≤ k) (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (bound : Rough (Fintype.card A) k) (S : SimpleCayley A (2 * k)) :
    HasSimpleKHamiltonDecomp (CayleyAdj S.gens) k := by
  have ordinary (i) := bound.ordinary hk (S.gens_ne_zero i)
  let i : Fin (2*k) := ⟨0,by omega⟩
  have size : 3 ≤ Fintype.card A := (ordinary_order (ordinary i)).trans
    (Nat.le_of_dvd Fintype.card_pos (addOrderOf_dvd_card))
  apply simple_of_ordinary S ordinary size
  exact fun L _ _ => higher k hk A bound L

end Alspach8Reg
