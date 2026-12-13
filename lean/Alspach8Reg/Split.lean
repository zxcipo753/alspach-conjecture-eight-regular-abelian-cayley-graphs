module

public import Alspach8Reg.Cyclic

@[expose] public section

namespace Alspach8Reg

variable {r s k : ℕ} {V : Type} [Fintype V]

noncomputable def colourSplit (r s : ℕ) : Fin (r + s) ≃ Fin r ⊕ Fin s :=
  (Fintype.equivFinOfCardEq
    (by simp : Fintype.card (Fin r ⊕ Fin s) = r + s)).symm

theorem combine_simple {P Q R : V → V → Prop} (p : HasSimpleKHamiltonDecomp P r)
    (q : HasSimpleKHamiltonDecomp Q s)
    (cover : ∀ x y, R x y ↔ P x y ∨ Q x y)
    (separate : ∀ x y a b, P x y → Q a b → ¬ SameUndirEdge x y a b) :
    HasSimpleKHamiltonDecomp R (r + s) := by
  obtain ⟨hn, t, ht, dt, ct⟩ := p
  obtain ⟨_, u, hu, du, cu⟩ := q
  let e := colourSplit r s
  let v := Sum.elim t u
  refine ⟨hn, fun c => v (e c), ?_, ?_, ?_⟩
  · intro c
    dsimp only
    cases e c with
    | inl a => exact ⟨hn, (ht a).bijective, fun i => (cover _ _).mpr (.inl ((ht a).step_adj i))⟩
    | inr b => exact ⟨hn, (hu b).bijective, fun i => (cover _ _).mpr (.inr ((hu b).step_adj i))⟩
  · intro c d hcd i j
    dsimp only
    have hne : e c ≠ e d := fun h => hcd (e.injective h)
    generalize e c = l, e d = m at hne ⊢
    cases l with
    | inl a =>
      cases m with
      | inl b => exact dt a b (fun h => hne (congrArg Sum.inl h)) i j
      | inr b => exact separate _ _ _ _ ((ht a).step_adj i) ((hu b).step_adj j)
    | inr a =>
      cases m with
      | inl b =>
        exact fun h => separate _ _ _ _ ((ht b).step_adj j) ((hu a).step_adj i)
          (SameUndirEdge.symm h)
      | inr b => exact du a b (fun h => hne (congrArg Sum.inr h)) i j
  · intro x y hxy
    rcases (cover x y).mp hxy with h | h
    · obtain ⟨a, i, ha⟩ := ct x y h
      refine ⟨e.symm (.inl a), i, ?_⟩
      dsimp only
      rw [Equiv.apply_symm_apply]
      exact ha
    · obtain ⟨b, i, hb⟩ := cu x y h
      refine ⟨e.symm (.inr b), i, ?_⟩
      dsimp only
      rw [Equiv.apply_symm_apply]
      exact hb

variable {A : Type} [AddCommGroup A] [Fintype A]

/-- Two sublists can even have identical directions. The sum equivalence partitions
the labels, independently of the group elements on the two sides. -/
theorem combine_labelled (L : LabelledOrdinaryCayley A k)
    (P : LabelledOrdinaryCayley A r) (Q : LabelledOrdinaryCayley A s)
    (e : (Fin r ⊕ Fin s) ≃ Fin k)
    (left : ∀ i, L.dirs (e (.inl i)) = P.dirs i)
    (right : ∀ j, L.dirs (e (.inr j)) = Q.dirs j)
    (p : HasLabelledKHamiltonDecomp A r P) (q : HasLabelledKHamiltonDecomp A s Q) :
    HasLabelledKHamiltonDecomp A k L := by
  obtain ⟨hn, t, f, ht, hf, ft⟩ := p
  obtain ⟨_, u, g, hu, hg, gu⟩ := q
  let v := Sum.elim t u
  let w : Fin r ⊕ Fin s → Fin (Fintype.card A) → Fin k × A :=
    Sum.elim (fun c i => (e (.inl (f c i).1), (f c i).2))
      (fun c i => (e (.inr (g c i).1), (g c i).2))
  have inj : Function.Injective (fun z : (Fin r ⊕ Fin s) × Fin (Fintype.card A) =>
      w z.1 z.2) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        simp [w] at h
        have he : (a, i) = (b, j) := hf.1 (Prod.ext h.1 h.2)
        exact congrArg (fun z : Fin r × Fin (Fintype.card A) =>
          ((Sum.inl z.1 : Fin r ⊕ Fin s), z.2)) he
      | inr b => simp [w] at h
    | inr a =>
      cases b with
      | inl b => simp [w] at h
      | inr b =>
        simp [w] at h
        have he : (a, i) = (b, j) := hg.1 (Prod.ext h.1 h.2)
        exact congrArg (fun z : Fin s × Fin (Fintype.card A) =>
          ((Sum.inr z.1 : Fin r ⊕ Fin s), z.2)) he
  refine ⟨hn, fun c => v (e.symm c), fun c => w (e.symm c), ?_, ⟨?_, ?_⟩, ?_⟩
  · intro c
    dsimp only
    cases e.symm c with
    | inl a => exact ht a
    | inr b => exact hu b
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    have he : (e.symm a, i) = (e.symm b, j) := inj h
    exact Prod.ext (e.symm.injective (congrArg Prod.fst he))
      (congrArg (fun z : (Fin r ⊕ Fin s) × Fin (Fintype.card A) => z.2) he)
  · rintro ⟨c, x⟩
    obtain ⟨a, rfl⟩ := e.surjective c
    cases a with
    | inl a =>
      obtain ⟨⟨b, i⟩, hi⟩ := hf.2 (a, x)
      refine ⟨(e (.inl b), i), ?_⟩
      change w (e.symm (e (.inl b))) i = _
      rw [Equiv.symm_apply_apply]
      exact congrArg (fun z : Fin r × A => (e (.inl z.1), z.2)) hi
    | inr a =>
      obtain ⟨⟨b, i⟩, hi⟩ := hg.2 (a, x)
      refine ⟨(e (.inr b), i), ?_⟩
      change w (e.symm (e (.inr b))) i = _
      rw [Equiv.symm_apply_apply]
      exact congrArg (fun z : Fin s × A => (e (.inr z.1), z.2)) hi
  · intro c i
    dsimp only
    cases e.symm c with
    | inl a =>
      change SameUndirEdge (t a i) (t a (cycNext (by omega) i)) (f a i).2
        ((f a i).2 + L.dirs (e (.inl (f a i).1)))
      rw [left]
      exact ft a i
    | inr a =>
      change SameUndirEdge (u a i) (u a (cycNext (by omega) i)) (g a i).2
        ((g a i).2 + L.dirs (e (.inr (g a i).1)))
      rw [right]
      exact gu a i

end Alspach8Reg
