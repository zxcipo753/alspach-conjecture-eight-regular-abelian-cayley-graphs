module

public import Alspach8Reg.Split

@[expose] public section

namespace Alspach8Reg

variable {A : Type} [AddCommGroup A] [Fintype A]

theorem one_direction (L : LabelledOrdinaryCayley A 1) : HasLabelledKHamiltonDecomp A 1 L := by
  apply repeated_tours L (by decide)
  intro i j
  rw [Subsingleton.elim i j]
  exact Coincident.refl _

/-- For two ordinary directions the exceptional quartic markings cannot occur. -/
theorem quartic_ordinary [DecidableEq A] (bfm : BFM89Hypothesis) (L : LabelledOrdinaryCayley A 2) :
    HasLabelledKHamiltonDecomp A 2 L := by
  by_cases hd : DistinctDirections L.dirs
  · exact distinct_lift L hd (bfm A (signedCayley L hd))
  unfold DistinctDirections at hd
  push Not at hd
  obtain ⟨i, j, hij, hne⟩ := hd
  apply repeated_tours L (by decide)
  intro a b
  have ha : a = i ∨ a = j := by omega
  have hb : b = i ∨ b = j := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
  · exact Coincident.refl _
  · exact hij
  · exact hij.symm
  · exact Coincident.refl _

/-- Four incidences, paired by reversal. A fixed label supplies one rung per
two-element orbit. A nonfixed pair supplies one edge per positive tail. -/
structure QuarticMarking (A : Type) [AddCommGroup A] where
  inc : Fin 4 → A
  nonzero : ∀ i, inc i ≠ 0
  rev : Equiv.Perm (Fin 4)
  involutive : Function.Involutive rev
  neg : ∀ i, inc (rev i) = -inc i
  fixed : ∀ i, rev i = i ↔ inc i + inc i = 0
  connected : ∀ x y, CayleyReach inc x y

namespace QuarticMarking

variable (M : QuarticMarking A)

def Exceptional : Prop :=
  (∃ x b : A, ∃ e : Equiv.Perm (Fin 4),
    M.inc (e 0) = x ∧ M.inc (e 1) = x ∧ M.inc (e 2) = b ∧ M.inc (e 3) = -b ∧
    x + x = 0 ∧ b + b ≠ 0 ∧
    ((Fintype.card A = 2 * addOrderOf b ∧ Odd (addOrderOf b)) ∨
     (∃ m : ℕ, 4 ≤ m ∧ Even m ∧ Fintype.card A = 2 * m ∧
       addOrderOf b = 2 * m ∧ x = m • b))) ∨
  (∃ x y : A, ∃ e : Equiv.Perm (Fin 4), Fintype.card A = 4 ∧
    x + x = 0 ∧ y + y = 0 ∧ x ≠ y ∧
    M.inc (e 0) = x ∧ M.inc (e 1) = x ∧ M.inc (e 2) = x ∧ M.inc (e 3) = y)

/-- A linear ordering of the vertices is used solely to pick a tail on a rung. -/
def IsTail (number : A ≃ Fin (Fintype.card A)) (p : Fin 4 × A) : Prop :=
  p.1 < M.rev p.1 ∨ (M.rev p.1 = p.1 ∧ number p.2 < number (p.2 + M.inc p.1))

def graph (number : A ≃ Fin (Fintype.card A)) :
    EdgeIdGraph A {p : Fin 4 × A // M.IsTail number p} where
  ends p := (p.val.2, p.val.2 + M.inc p.val.1)
  no_loops := by
    intro p h
    change p.val.2 = p.val.2 + M.inc p.val.1 at h
    exact M.nonzero _ (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem simple_nonexceptional (h : Function.Injective M.inc) : ¬ M.Exceptional := by
  rintro (⟨x, b, e, h₀, h₁, _⟩ | ⟨x, y, e, _, _, _, _, h₀, h₁, _⟩) <;>
    exact (by decide : (0 : Fin 4) ≠ 1) (e.injective (h (h₀.trans h₁.symm)))

theorem simple_tours [DecidableEq A] (bfm : BFM89Hypothesis) (h : Function.Injective M.inc) :
    HasSimpleKHamiltonDecomp (CayleyAdj M.inc) 2 :=
  bfm A ⟨M.inc, M.nonzero, h, fun i => ⟨M.rev i, (M.neg i).symm⟩, M.connected⟩

end QuarticMarking

end Alspach8Reg

namespace Alspach8Reg.QuarticMarking

variable {A : Type} [AddCommGroup A] [Fintype A]
  (M : QuarticMarking A) (number : A ≃ Fin (Fintype.card A))

theorem tail_reverse (i : Fin 4) (x : A) (h : ¬ M.IsTail number (i, x)) :
    M.IsTail number (M.rev i, x + M.inc i) := by
  change ¬ (i < M.rev i ∨ M.rev i = i ∧ number x < number (x + M.inc i)) at h
  change M.rev i < M.rev (M.rev i) ∨ M.rev (M.rev i) = M.rev i ∧
    number (x + M.inc i) < number (x + M.inc i + M.inc (M.rev i))
  rw [M.involutive, M.neg, add_neg_cancel_right]
  rcases lt_trichotomy (M.rev i) i with hl | he | hg
  · exact .inl hl
  · refine .inr ⟨he.symm, lt_of_le_of_ne (le_of_not_gt (fun g => h (.inr ⟨he, g⟩))) ?_⟩
    intro heq
    exact M.nonzero i (add_left_cancel ((number.injective heq).trans (add_zero _).symm))
  · exact (h (.inl hg)).elim

theorem graph_adj (x y : A) :
    CayleyAdj M.inc x y ↔ (M.graph number).Adj x y := by
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : M.IsTail number (i, x)
    · exact ⟨⟨(i, x), h⟩, .inl ⟨rfl, rfl⟩⟩
    · refine ⟨⟨_, M.tail_reverse number i x h⟩, .inr ⟨?_, rfl⟩⟩
      change x = x + M.inc i + M.inc (M.rev i)
      rw [M.neg, add_neg_cancel_right]
  · rintro ⟨⟨⟨i, z⟩, _⟩, h⟩
    change SameUndirEdge x y z (z + M.inc i) at h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨i, by rw [hx, hy]⟩
    · exact ⟨M.rev i, by rw [hx, hy, M.neg, add_neg_cancel_right]⟩

theorem graph_simple (hinj : Function.Injective M.inc) : (M.graph number).IsSimple := by
  rintro ⟨⟨i, x⟩, hi⟩ ⟨⟨j, y⟩, hj⟩ h
  change SameUndirEdge x (x + M.inc i) y (y + M.inc j) at h
  rcases h with ⟨rfl, h⟩ | ⟨h, g⟩
  · exact Subtype.ext (Prod.ext (hinj (add_left_cancel h)) rfl)
  · have he : j = M.rev i := by
      apply hinj
      rw [M.neg]
      apply add_left_cancel (a := y)
      rw [← h, ← g, add_neg_cancel_right]
    change i < M.rev i ∨ M.rev i = i ∧ number x < number (x + M.inc i) at hi
    change j < M.rev j ∨ M.rev j = j ∧ number y < number (y + M.inc j) at hj
    rw [← h] at hj
    rw [he, M.involutive] at hj
    rw [g] at hi
    omega

theorem simple_labelled [DecidableEq A] (bfm : BFM89Hypothesis) (h : Function.Injective M.inc) :
    HasEdgeIdKHamiltonDecomp (M.graph number) 2 ↔ ¬ M.Exceptional :=
  ⟨fun _ => M.simple_nonexceptional h, fun _ =>
    (M.simple_tours bfm h).toLabelled (M.graph_simple number h) (M.graph_adj number)⟩

end Alspach8Reg.QuarticMarking
