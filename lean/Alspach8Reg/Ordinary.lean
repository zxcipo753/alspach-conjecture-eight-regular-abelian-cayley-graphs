module

public import Alspach8Reg.Transport

@[expose] public section

namespace Alspach8Reg

variable {A : Type} [AddCommGroup A] {k : ℕ}

theorem Coincident.symm {x y : A} (h : Coincident x y) : Coincident y x :=
  h.elim (fun e => .inl e.symm) (fun e => .inr (by rw [e, neg_neg]))

theorem Coincident.refl (x : A) : Coincident x x := .inl rfl

theorem Coincident.trans {x y z : A} (h : Coincident x y) (g : Coincident y z) :
    Coincident x z := by
  rcases h with h | h <;> rcases g with g | g <;> simp [Coincident, h, g]

theorem labelled_adj (L : LabelledOrdinaryCayley A k) (x y : A) :
    OrdinaryAdj L.dirs x y ↔ (labelledEdgeGraph A L.dirs).Adj x y := by
  constructor
  · rintro ⟨i, h | h⟩
    · exact ⟨(i, x), .inl ⟨rfl, h.symm⟩⟩
    · exact ⟨(i, y), .inr ⟨h.symm, rfl⟩⟩
  · rintro ⟨⟨i, z⟩, h⟩
    change SameUndirEdge x y z (z + L.dirs i) at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, .inl rfl⟩
    · exact ⟨i, .inr rfl⟩

theorem labelled_simple (L : LabelledOrdinaryCayley A k) (hd : DistinctDirections L.dirs) :
    (labelledEdgeGraph A L.dirs).IsSimple := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  change SameUndirEdge x (x + L.dirs i) y (y + L.dirs j) at h
  rcases h with ⟨rfl, h⟩ | ⟨h, g⟩
  · exact Prod.ext (hd i j (.inl (add_left_cancel h))) rfl
  · have he : L.dirs j + L.dirs i = 0 := by
      apply add_left_cancel (a := y)
      rw [← add_assoc, ← h, g, add_zero]
    have hji := hd j i (.inr (eq_neg_iff_add_eq_zero.mpr he))
    subst j
    exact (L.dirs_not_two_torsion i he).elim

noncomputable def pairIndex (k : ℕ) : Fin (2 * k) ≃ Bool × Fin k :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Bool × Fin k) = 2 * k)).symm

def signedStep (d : Fin k → A) (p : Bool × Fin k) : A :=
  if p.1 then -d p.2 else d p.2

theorem signed_injective (L : LabelledOrdinaryCayley A k) (hd : DistinctDirections L.dirs) :
    Function.Injective (signedStep L.dirs) := by
  have hne : ∀ i j, L.dirs i ≠ -L.dirs j := by
    intro i j he
    have hij := hd i j (.inr he)
    subst j
    exact L.dirs_not_two_torsion i (eq_neg_iff_add_eq_zero.mp he)
  rintro ⟨a, i⟩ ⟨b, j⟩ he
  cases a <;> cases b
  · exact Prod.ext rfl (hd i j (.inl he))
  · exact (hne i j he).elim
  · exact (hne j i he.symm).elim
  · exact Prod.ext rfl (hd i j (.inl (neg_injective he)))

theorem signed_adj (d : Fin k → A) (x y : A) :
    OrdinaryAdj d x y ↔ CayleyAdj (signedStep d ∘ pairIndex k) x y := by
  constructor
  · rintro ⟨i, h | h⟩
    · refine ⟨(pairIndex k).symm (false, i), ?_⟩
      rw [Function.comp_apply, Equiv.apply_symm_apply]
      exact h
    · refine ⟨(pairIndex k).symm (true, i), ?_⟩
      rw [Function.comp_apply, Equiv.apply_symm_apply]
      change x + -d i = y
      rw [← h, add_neg_cancel_right]
  · rintro ⟨j, h⟩
    rw [Function.comp_apply] at h
    obtain ⟨b, i, eq⟩ : ∃ b i, pairIndex k j = (b, i) :=
      ⟨(pairIndex k j).1, (pairIndex k j).2, rfl⟩
    rw [eq] at h
    cases b
    · exact ⟨i, .inl h⟩
    · change x + -d i = y at h
      exact ⟨i, .inr (by rw [← h, neg_add_cancel_right])⟩

noncomputable def signedCayley (L : LabelledOrdinaryCayley A k)
    (hd : DistinctDirections L.dirs) : SimpleCayley A (2 * k) where
  gens := signedStep L.dirs ∘ pairIndex k
  gens_ne_zero := by
    intro i
    have h := ordinary_ne_zero (L.dirs_not_two_torsion (pairIndex k i).2)
    change (if (pairIndex k i).1 then -L.dirs (pairIndex k i).2 else L.dirs (pairIndex k i).2) ≠ 0
    split
    · exact neg_ne_zero.mpr h
    · exact h
  gens_inj := (signed_injective L hd).comp (pairIndex k).injective
  gens_neg_closed := by
    intro i
    refine ⟨(pairIndex k).symm (!(pairIndex k i).1, (pairIndex k i).2), ?_⟩
    rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply]
    generalize pairIndex k i = p
    rcases p with ⟨b, j⟩
    cases b <;> simp [signedStep]
  connected := by
    intro x y
    have r := L.connected x y
    induction r with
    | refl => exact .refl
    | tail _ h ih => exact .tail ih ((signed_adj _ _ _).mp h)

theorem distinct_lift [Fintype A] (L : LabelledOrdinaryCayley A k)
    (hd : DistinctDirections L.dirs)
    (h : HasSimpleKHamiltonDecomp (CayleyAdj (signedCayley L hd).gens) k) :
    HasLabelledKHamiltonDecomp A k L :=
  h.toLabelled (labelled_simple L hd)
    (fun x y => (signed_adj L.dirs x y).symm.trans (labelled_adj L x y))

end Alspach8Reg

namespace Alspach8Reg

variable {A : Type} [AddCommGroup A] {k : ℕ}

theorem unsigned_labels (S : SimpleCayley A (2*k))
    (ordinary : ∀ i, S.gens i + S.gens i ≠ 0) :
    ∃ L : LabelledOrdinaryCayley A k, DistinctDirections L.dirs ∧
      ∀ x y, CayleyAdj S.gens x y ↔ OrdinaryAdj L.dirs x y := by
  choose r hr using S.gens_neg_closed
  have invol (i) : r (r i) = i := S.gens_inj (by rw [← hr,← hr,neg_neg])
  have inj : Function.Injective r := fun i j h =>
    (invol i).symm.trans ((congrArg r h).trans (invol j))
  have fixed (i) : r i ≠ i := by
    intro h
    have eq := hr i
    rw [h] at eq
    exact ordinary i (eq_neg_iff_add_eq_zero.mp eq.symm)
  let P := Finset.univ.filter fun i => i < r i
  have eq : P.image r = Finset.univ \ P := by
    ext i
    simp only [P,Finset.mem_image,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨j,h,rfl⟩
      rw [invol]; exact not_lt.mpr h.le
    · intro h
      refine ⟨r i,?_,invol _⟩
      rw [invol]; exact lt_of_le_of_ne (le_of_not_gt h) (fixed _)
  have size : Fintype.card ↥P = k := by
    have count := congrArg Finset.card eq
    rw [Finset.card_image_of_injective _ inj,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin] at count
    rw [Fintype.card_coe]
    omega
  let e := (Fintype.equivFinOfCardEq size).symm
  let idx (i) := (e i).val
  let d (i) := S.gens (idx i)
  have pos (i) : idx i < r (idx i) := (Finset.mem_filter.mp (e i).property).2
  have onto (j) (h : j < r j) : ∃ i, idx i = j := by
    obtain ⟨i,g⟩ := e.surjective ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    exact ⟨i,congrArg Subtype.val g⟩
  have adj (x y) : CayleyAdj S.gens x y ↔ OrdinaryAdj d x y := by
    constructor
    · rintro ⟨j,rfl⟩
      by_cases h : j < r j
      · obtain ⟨i,rfl⟩ := onto j h
        exact ⟨i,.inl rfl⟩
      · obtain ⟨i,hi⟩ := onto (r j) (by
          rw [invol]; exact lt_of_le_of_ne (le_of_not_gt h) (fixed _))
        exact ⟨i,.inr (by unfold d; rw [hi,← hr,add_neg_cancel_right])⟩
    · rintro ⟨i,h | h⟩
      · exact ⟨idx i,h⟩
      · exact ⟨r (idx i),by rw [← hr,← h]; exact add_neg_cancel_right _ _⟩
  have conn (x y) : OrdinaryReach d x y := by
    have h := S.connected x y
    induction h with
    | refl => exact .refl
    | tail _ a ih => exact .tail ih ((adj _ _).mp a)
  refine ⟨⟨d,fun i => ordinary (idx i),conn⟩,?_,adj⟩
  intro i j h
  change Coincident (S.gens (idx i)) (S.gens (idx j)) at h
  rcases h with h | h
  · exact e.injective (Subtype.ext (S.gens_inj h))
  · have ne := S.gens_inj (h.trans (hr _))
    have bad := pos i
    rw [ne,invol] at bad
    exact (lt_asymm bad (pos j)).elim

theorem simple_of_ordinary [Fintype A] (S : SimpleCayley A (2*k))
    (ordinary : ∀ i, S.gens i + S.gens i ≠ 0) (hn : 3 ≤ Fintype.card A)
    (solve : ∀ L : LabelledOrdinaryCayley A k, DistinctDirections L.dirs →
      (∀ x y, CayleyAdj S.gens x y ↔ OrdinaryAdj L.dirs x y) → HasLabelledKHamiltonDecomp A k L) :
    HasSimpleKHamiltonDecomp (CayleyAdj S.gens) k := by
  obtain ⟨L,hd,adj⟩ := unsigned_labels S ordinary
  exact HasEdgeIdKHamiltonDecomp.toSimple (solve L hd adj) hn (labelled_simple L hd)
    (fun x y => (adj x y).trans (labelled_adj L x y))

end Alspach8Reg
