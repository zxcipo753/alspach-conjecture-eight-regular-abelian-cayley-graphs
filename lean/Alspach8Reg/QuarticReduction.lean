module

public import Alspach8Reg.RungClassification

@[expose] public section

namespace Alspach8Reg

namespace QuarticMarking

variable {A : Type} [AddCommGroup A] [Fintype A] (M : QuarticMarking A)

def Ordinary : Prop := ∀ i, M.inc i + M.inc i ≠ 0

omit [Fintype A] in
theorem two_tails (h : M.Ordinary) : ∃ e : Fin 2 → Fin 4,
    Function.Injective e ∧ (∀ i, e i < M.rev (e i)) ∧ ∀ j, j < M.rev j → ∃ i, e i = j := by
  let T := Finset.univ.filter (fun j => j < M.rev j)
  have ne (i) : M.rev i ≠ i := fun e => h i ((M.fixed i).mp e)
  have he : T.image M.rev = Finset.univ \ T := by
    ext j
    simp only [T, Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [M.involutive]
      exact not_lt.mpr hi.le
    · intro hi
      refine ⟨M.rev j, ?_, M.involutive j⟩
      rw [M.involutive]
      exact lt_of_le_of_ne (le_of_not_gt hi) (ne _)
  have size : Fintype.card ↥T = 2 := by
    have eq := congrArg Finset.card he
    rw [Finset.card_image_of_injective _ M.rev.injective,
      Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin] at eq
    rw [Fintype.card_coe]
    omega
  let e := (Fintype.equivFinOfCardEq size).symm
  refine ⟨fun i => (e i).val, fun _ _ g => e.injective (Subtype.ext g),
    fun i => (Finset.mem_filter.mp (e i).property).2, ?_⟩
  intro j hj
  obtain ⟨i, hi⟩ := e.surjective ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  exact ⟨i, congrArg Subtype.val hi⟩

theorem no_exception (h : M.Ordinary) : ¬ M.Exceptional := by
  rintro (⟨x, b, e, eq, _, _, _, hx, _⟩ | ⟨x, y, e, _, hx, _, _, eq, _⟩) <;>
    exact h (e 0) (by rw [eq, hx])

theorem ordinary_labelled [DecidableEq A] (bfm : BFM89Hypothesis)
    (number : A ≃ Fin (Fintype.card A)) (h : M.Ordinary) :
    HasEdgeIdKHamiltonDecomp (M.graph number) 2 := by
  obtain ⟨e, inj, pos, onto⟩ := M.two_tails h
  let d (i : Fin 2) := M.inc (e i)
  have conn : ∀ x y, OrdinaryReach d x y := by
    intro x y
    have r := M.connected x y
    induction r with
    | refl => exact .refl
    | tail _ g ih =>
      obtain ⟨j, rfl⟩ := g
      apply Relation.ReflTransGen.tail ih
      by_cases hj : j < M.rev j
      · obtain ⟨i, rfl⟩ := onto j hj
        exact ⟨i, .inl rfl⟩
      · have ne : M.rev j ≠ j := fun p => h j ((M.fixed j).mp p)
        obtain ⟨i, hi⟩ := onto (M.rev j) (by
          rw [M.involutive]; exact lt_of_le_of_ne (le_of_not_gt hj) ne)
        exact ⟨i, .inr (by unfold d; rw [hi, M.neg, add_neg_cancel_right])⟩
  let L : LabelledOrdinaryCayley A 2 := ⟨d, fun _ => h _, conn⟩
  let f (z : Fin 2 × A) : {p : Fin 4 × A // M.IsTail number p} :=
    ⟨(e z.1, z.2), .inl (pos _)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b he
      have eq : (e a.1, a.2) = (e b.1, b.2) := congrArg Subtype.val he
      exact Prod.ext (inj (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
    · rintro ⟨⟨i, x⟩, hi⟩
      have g : i < M.rev i := hi.resolve_right (fun eq => h i ((M.fixed i).mp eq.1))
      obtain ⟨j, rfl⟩ := onto i g
      exact ⟨(j, x), rfl⟩
  have a := quartic_ordinary bfm L
  unfold HasLabelledKHamiltonDecomp at a
  exact a.transport (Equiv.refl A) (Equiv.ofBijective f bij) (fun _ => SameUndirEdge.refl _ _)

end QuarticMarking

def QuarticClassification : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A],
    2 ≤ Fintype.card A → ∀ (M : QuarticMarking A) (number : A ≃ Fin (Fintype.card A)),
      HasEdgeIdKHamiltonDecomp (M.graph number) 2 ↔ ¬ M.Exceptional

theorem quartic_quotient_classification (bfm : BFM89Hypothesis) : QuarticClassification := by
  intro A _ _ _ hn M number
  refine ⟨M.necessary number, fun ok => ?_⟩
  by_cases inj : Function.Injective M.inc
  · exact (M.simple_labelled number bfm inj).mpr ok
  by_cases ho : M.Ordinary
  · exact M.ordinary_labelled bfm number ho
  unfold QuarticMarking.Ordinary at ho
  push Not at ho
  exact M.repeated_tours number hn inj ho ok

end Alspach8Reg
