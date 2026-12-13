module

public import Alspach8Reg.EightInvolutions
public import Alspach8Reg.QuarticReduction
public import Alspach8Reg.HigherValencies
public import Alspach8Reg.TwistedCollision
public import Alspach8Reg.OcticProjection

@[expose] public section

namespace Alspach8Reg.Binary

variable {A : Type} [AddCommGroup A] [DecidableEq A]

theorem grow (S : EightRegCayley A) (inv : ∀ i, S.gens i + S.gens i = 0)
    (s : Finset (Fin 8)) :
    ∃ (T : Finset A) (r : ℕ), 0 ∈ T ∧ (∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) ∧
      (∀ i ∈ s, S.gens i ∈ T) ∧ T.card = 2 ^ r ∧ r ≤ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{0}, 0, by simp, ?_, by simp, rfl, Nat.zero_le _⟩
    simp
  | @insert i s hi ih =>
    obtain ⟨T, r, zero, add, contains, card, hr⟩ := ih
    rw [Finset.card_insert_of_notMem hi]
    by_cases h : S.gens i ∈ T
    · refine ⟨T, r, zero, add, ?_, card, by omega⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h
      · exact contains j hj
    let U := T.image (fun x => S.gens i + x)
    have dis : Disjoint T U := by
      rw [Finset.disjoint_left]
      intro x hx h'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h'
      have g := add _ hx y hy
      rw [add_assoc, exponent_two S inv, add_zero] at g
      exact h g
    have mem (x : A) (hx : x ∈ T) : S.gens i + x ∈ T ∪ U :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
    refine ⟨T ∪ U, r + 1, Finset.mem_union_left _ zero, ?_, ?_, ?_, by omega⟩
    · intro x hx y hy
      rcases Finset.mem_union.mp hx with a | a <;> rcases Finset.mem_union.mp hy with b | b
      · exact Finset.mem_union_left _ (add _ a _ b)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp b
        rw [add_left_comm]
        exact mem _ (add _ a _ hz)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp a
        rw [add_assoc]
        exact mem _ (add _ hz _ b)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp a
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp b
        rw [add_add_add_comm, inv, zero_add]
        exact Finset.mem_union_left _ (add _ hu _ hv)
    · intro j hj
      rcases Finset.mem_insert.mp hj with hj | hj
      · rw [hj]
        simpa using mem 0 zero
      · exact Finset.mem_union_left _ (contains j hj)
    · unfold U at dis ⊢
      rw [Finset.card_union_of_disjoint dis, translate_size, card, pow_succ, Nat.mul_two]

theorem order [Fintype A] (S : EightRegCayley A) (inv : ∀ i, S.gens i + S.gens i = 0) :
    ∃ r : ℕ, Fintype.card A = 2 ^ r ∧ r ≤ 8 := by
  obtain ⟨T, r, zero, add, inc, size, bound⟩ := grow S inv Finset.univ
  have all (x : A) : x ∈ T := by
    have h := S.connected 0 x
    induction h with
    | refl => exact zero
    | tail _ h ih =>
      obtain ⟨i, rfl⟩ := h
      exact add _ ih _ (inc i (Finset.mem_univ _))
  have eq : T = Finset.univ := Finset.eq_univ_of_forall all
  rw [eq, Finset.card_univ] at size
  rw [Finset.card_univ, Fintype.card_fin] at bound
  exact ⟨r, size, bound⟩

end Alspach8Reg.Binary

namespace Alspach8Reg

theorem order_lower {A : Type} [AddCommGroup A] [Fintype A] (S : EightRegCayley A) :
    9 ≤ Fintype.card A := by
  classical
  let T := Finset.univ.image S.gens
  have h : 0 ∉ T := by
    intro hn
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hn
    exact S.gens_ne_zero i he
  have le := Finset.card_le_univ (insert 0 T)
  rw [Finset.card_insert_of_notMem h] at le
  unfold T at le
  rw [Finset.card_image_of_injective _ S.gens_inj, Finset.card_univ, Fintype.card_fin] at le
  exact le

theorem all_binary (bfm : BFM89Hypothesis) (st : Stong91Hypothesis)
    (certs : Alspach8RegFiniteCerts) {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : EightRegCayley A) (inv : ∀ i, S.gens i + S.gens i = 0) :
    HasFourHamiltonDecomp A S := by
  have low := order_lower S
  obtain ⟨r, hr, le⟩ := Binary.order S inv
  by_cases h : Fintype.card A = 16 ∨ Fintype.card A = 256
  · exact eight_involutions_extremal_ranks bfm st A S inv h
  apply certs.binary A S inv
  interval_cases r <;> norm_num at hr <;> omega

def QuarticSplit {A : Type} [AddCommGroup A] (S : EightRegCayley A) : Prop :=
  ∃ P Q : SimpleCayley A 4,
    (∀ x y, CayleyAdj S.gens x y ↔ CayleyAdj P.gens x y ∨ CayleyAdj Q.gens x y) ∧
    (∀ x y a b, CayleyAdj P.gens x y → CayleyAdj Q.gens a b → ¬ SameUndirEdge x y a b)

/-- A presentation of the octic as a rotation bundle with a specified vertex map. -/
def LargePresentation {A : Type} [AddCommGroup A] (S : EightRegCayley A) : Prop :=
  ∃ w N, LargeRange 4 w N ∧ ∃ (B : RotationBundle 4 w N) (f : (Fin N × Fin w) ≃ A),
    B.graph.IsSimple ∧ ∀ x y, B.graph.Adj x y ↔ CayleyAdj S.gens (f x) (f y)

theorem from_large {A : Type} [AddCommGroup A] [Fintype A] (S : EightRegCayley A)
    (lift : LargeBase) (h : LargePresentation S) : HasFourHamiltonDecomp A S := by
  obtain ⟨w, N, range, B, f, simple, adj⟩ := h
  have size : 3 ≤ Fintype.card (Fin N × Fin w) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact le_trans (by decide : 3 ≤ 3 * 3) (Nat.mul_le_mul B.columns B.width)
  have a : HasSimpleKHamiltonDecomp B.graph.Adj 4 :=
    (lift 4 w N (by decide) B.width range B).toSimple size simple (fun _ _ => Iff.rfl)
  exact a.transport f adj

/-- Unbounded cases in the reduction to the catalogues. This analytic input
is separate from the data about bounded orders in Alspach8RegFiniteCerts. -/
def OcticReduction : Prop :=
  BFM89Hypothesis → WLK09Hypothesis → PW26SexticHypothesis → Stong91Hypothesis →
  QuarticClassification → SpecGate.collision_quotient → LargeBase → Alspach8RegFiniteCerts →
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : EightRegCayley A),
    64 < Fintype.card A → (∃ i, S.gens i + S.gens i ≠ 0) →
    ¬ QuarticSplit S → ¬ LargePresentation S → ¬ OrdinaryReduction S →
    ¬ (Fintype.card A ≤ 14 * 7 ^ 4 ∧
      ∀ i, S.gens i + S.gens i ≠ 0 ∧ dirIndex (S.gens i) ≤ 7) → HasFourHamiltonDecomp A S

theorem alspach_eight_regular_from_inputs (bfm : BFM89Hypothesis) (wlk : WLK09Hypothesis)
    (pw : PW26SexticHypothesis) (st : Stong91Hypothesis) (certs : Alspach8RegFiniteCerts)
    (collisions : Grid.Remaining)
    (route : RotationRouting) (rest : OcticReduction) : SpecGate.alspach_eight_regular := by
  classical
  intro A _ _ _ S
  by_cases inv : ∀ i, S.gens i + S.gens i = 0
  · exact all_binary bfm st certs S inv
  by_cases tiny : Fintype.card A ≤ 16
  · exact certs.small A S (order_lower S) tiny
  by_cases bounded : Fintype.card A ≤ 64
  · exact certs.census A S (by omega) bounded
  by_cases split : QuarticSplit S
  · obtain ⟨P, Q, cover, dis⟩ := split
    exact combine_simple (bfm A P) (bfm A Q) cover dis
  have lift := large_base_rotation_lift route
  by_cases h : LargePresentation S
  · exact from_large S lift h
  have sextic := collision_quotient_theorem bfm wlk pw collisions
  by_cases good : OrdinaryReduction S
  · exact from_ordinary_reduction lift certs sextic S good
  by_cases direct : Fintype.card A ≤ 14 * 7 ^ 4 ∧
      ∀ i, S.gens i + S.gens i ≠ 0 ∧ dirIndex (S.gens i) ≤ 7
  · exact certs.direct A S (by omega) direct.1 direct.2
  push Not at inv
  exact rest bfm wlk pw st (quartic_quotient_classification bfm)
    sextic lift certs A S (by omega) inv split h good direct

end Alspach8Reg
