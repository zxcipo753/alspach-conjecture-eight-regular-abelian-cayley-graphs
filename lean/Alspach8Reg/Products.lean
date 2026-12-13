module

public import Alspach8Reg.Split

@[expose] public section

namespace Alspach8Reg

variable {V W E F : Type} {r s : ℕ}

def BoxAdj (P : V → V → Prop) (Q : W → W → Prop) (u v : V × W) : Prop :=
  (P u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ Q u.2 v.2)

namespace EdgeIdGraph

variable (G : EdgeIdGraph V E) (H : EdgeIdGraph W F)

theorem box_adj (u v : V × W) : (G.box H).Adj u v ↔ BoxAdj G.Adj H.Adj u v := by
  rcases u with ⟨x, y⟩
  rcases v with ⟨a, b⟩
  constructor
  · rintro ⟨⟨e, z⟩ | ⟨z, e⟩, h⟩
    · change SameUndirEdge (x, y) (a, b) ((G.ends e).1, z) ((G.ends e).2, z) at h
      rcases h with ⟨h, g⟩ | ⟨h, g⟩
      · exact .inl ⟨⟨e, .inl ⟨(Prod.mk.inj h).1, (Prod.mk.inj g).1⟩⟩,
          (Prod.mk.inj h).2.trans (Prod.mk.inj g).2.symm⟩
      · exact .inl ⟨⟨e, .inr ⟨(Prod.mk.inj h).1, (Prod.mk.inj g).1⟩⟩,
          (Prod.mk.inj h).2.trans (Prod.mk.inj g).2.symm⟩
    · change SameUndirEdge (x, y) (a, b) (z, (H.ends e).1) (z, (H.ends e).2) at h
      rcases h with ⟨h, g⟩ | ⟨h, g⟩
      · exact .inr ⟨(Prod.mk.inj h).1.trans (Prod.mk.inj g).1.symm,
          ⟨e, .inl ⟨(Prod.mk.inj h).2, (Prod.mk.inj g).2⟩⟩⟩
      · exact .inr ⟨(Prod.mk.inj h).1.trans (Prod.mk.inj g).1.symm,
          ⟨e, .inr ⟨(Prod.mk.inj h).2, (Prod.mk.inj g).2⟩⟩⟩
  · change (G.Adj x a ∧ y = b) ∨ (x = a ∧ H.Adj y b) → _
    rintro (⟨⟨e, h⟩, rfl⟩ | ⟨rfl, ⟨e, h⟩⟩)
    · exact ⟨.inl (e, y), SameUndirEdge.map (fun w => (w, y)) h⟩
    · exact ⟨.inr (x, e), SameUndirEdge.map (fun w => (x, w)) h⟩

theorem box_simple (hg : G.IsSimple) (hh : H.IsSimple) : (G.box H).IsSimple := by
  rintro (⟨e, y⟩ | ⟨x, e⟩) (⟨f, b⟩ | ⟨a, f⟩) h
  · have he := hg e f (SameUndirEdge.map Prod.fst h)
    have hy : y = b := (SameUndirEdge.map Prod.snd h).elim And.left And.left
    rw [he, hy]
  · have he : SameUndirEdge (G.ends e).1 (G.ends e).2 a a := SameUndirEdge.map Prod.fst h
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact (G.no_loops e (h₁.trans h₂.symm)).elim
  · have he : SameUndirEdge (H.ends e).1 (H.ends e).2 b b := SameUndirEdge.map Prod.snd h
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact (H.no_loops e (h₁.trans h₂.symm)).elim
  · have he := hh e f (SameUndirEdge.map Prod.snd h)
    have hx : x = a := (SameUndirEdge.map Prod.fst h).elim And.left And.left
    rw [he, hx]

end EdgeIdGraph

variable [Fintype V] [Fintype W]

theorem realise_simple {P : V → V → Prop} (p : HasSimpleKHamiltonDecomp P r)
    (sym : ∀ x y, P x y → P y x) :
    ∃ G : EdgeIdGraph V (Fin r × Fin (Fintype.card V)),
      G.IsSimple ∧ (∀ x y, P x y ↔ G.Adj x y) ∧ HasEdgeIdKHamiltonDecomp G r := by
  obtain ⟨hn, t, ham, disj, cov⟩ := p
  let G : EdgeIdGraph V (Fin r × Fin (Fintype.card V)) :=
    { ends := fun z => (t z.1 z.2, t z.1 (cycNext (by omega) z.2))
      no_loops := fun z h => cycNext_ne (by omega) z.2 ((ham z.1).bijective.1 h) }
  refine ⟨G, ?_, ?_, by omega, t, fun c i => (c, i), fun c => (ham c).bijective,
    Function.bijective_id, fun c i => SameUndirEdge.refl _ _⟩
  · rintro ⟨c, i⟩ ⟨d, j⟩ h
    by_cases hc : c = d
    · subst d
      exact Prod.ext rfl (step_unique hn (ham c).bijective.1 h)
    · exact (disj c d hc i j h).elim
  · intro x y
    constructor
    · intro h
      obtain ⟨c, i, g⟩ := cov x y h
      exact ⟨(c, i), g⟩
    · rintro ⟨⟨c, i⟩, h⟩
      change SameUndirEdge x y (t c i) (t c (cycNext (by omega) i)) at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (ham c).step_adj i
      · exact sym _ _ ((ham c).step_adj i)

theorem stong_simple (st : Stong91Hypothesis) {P : V → V → Prop} {Q : W → W → Prop}
    (p : HasSimpleKHamiltonDecomp P r) (q : HasSimpleKHamiltonDecomp Q s)
    (ps : ∀ x y, P x y → P y x) (qs : ∀ x y, Q x y → Q y x)
    (hr : 1 ≤ r) (hrs : r ≤ s)
    (test : s ≤ 3 * r ∨ 3 ≤ r ∨ Even (Fintype.card V) ∨
      6 * ((s + r - 1) / r) - 3 ≤ Fintype.card W) :
    HasSimpleKHamiltonDecomp (BoxAdj P Q) (r + s) := by
  obtain ⟨G, gs, ga, gd⟩ := realise_simple p ps
  obtain ⟨H, hs, ha, hd⟩ := realise_simple q qs
  have h := st V W _ _ G H r s gs hs hr hrs test gd hd
  refine h.toSimple ?_ (G.box_simple H gs hs) ?_
  · obtain ⟨hv, _⟩ := p
    obtain ⟨hw, _⟩ := q
    rw [Fintype.card_prod]
    exact le_trans (by decide : 3 ≤ 3 * 3) (Nat.mul_le_mul hv hw)
  · intro x y
    rw [G.box_adj H]
    unfold BoxAdj
    rw [ga, ha]

end Alspach8Reg
