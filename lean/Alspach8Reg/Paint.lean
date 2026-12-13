module

public import Alspach8Reg.Factors
public import Alspach8Reg.CollisionGrid

@[expose] public section

namespace Alspach8Reg

variable {V E : Type} [Fintype V] [Fintype E] {k : ℕ}

/-- An orientation bit selects the outgoing end. The two signs of an incidence
are counted separately, including for parallel edges. -/
abbrev Ink (k : ℕ) := Fin k × Bool

def reverseInk (i : Ink k) : Ink k := (i.1, !i.2)

def Hits (G : EdgeIdGraph V E) (p : E → Ink k) (x : V) (u : Ink k) : Prop :=
  ∃ e, ((G.ends e).1 = x ∧ p e = u) ∨ ((G.ends e).2 = x ∧ reverseInk (p e) = u)

def MonochromeConnected (G : EdgeIdGraph V E) (p : E → Ink k) : Prop :=
  ∀ (c : Fin k) (f : V → Bool), (∀ e, (p e).1 = c → f (G.ends e).1 = f (G.ends e).2) →
    ∀ a b, f a = f b

theorem paint_tours (G : EdgeIdGraph V E) (p : E → Ink k) (hn : 2 ≤ Fintype.card V)
    (hc : Fintype.card E = Fintype.card (Fin k × V))
    (all : ∀ x u, Hits G p x u) (one : MonochromeConnected G p) :
    HasEdgeIdKHamiltonDecomp G k := by
  classical
  let atEnd (b : Bool) (e : E) :=
    ((p e).1, if (p e).2 = b then (G.ends e).1 else (G.ends e).2)
  have bij (b : Bool) : Function.Bijective (atEnd b) := by
    apply bijective_of_surjection _
    refine ⟨?_, hc⟩
    rintro ⟨c, x⟩
    obtain ⟨e, ⟨he, g⟩ | ⟨he, g⟩⟩ := all x (c, b)
    · exact ⟨e, by simp [atEnd, g, he]⟩
    · have h₁ : (p e).1 = c := congrArg Prod.fst g
      have h₂ : (!(p e).2) = b := congrArg Prod.snd g
      have ne : (p e).2 ≠ b := by
        intro heq
        rw [heq] at h₂
        cases b <;> contradiction
      exact ⟨e, by simp [atEnd, h₁, ne, he]⟩
  let src := Equiv.ofBijective _ (bij false)
  let dst := Equiv.ofBijective _ (bij true)
  let next (c : Fin k) (x : V) := (dst (src.symm (c, x))).2
  have step (c x) : dst (src.symm (c, x)) = (c, next c x) := by
    apply Prod.ext
    · change (src (src.symm (c, x))).1 = c
      exact congrArg Prod.fst (src.apply_symm_apply (c, x))
    · rfl
  have nb (c) : Function.Bijective (next c) := by
    apply bijective_of_injection _
    refine ⟨?_, rfl⟩
    intro x y h
    have eq : dst (src.symm (c, x)) = dst (src.symm (c, y)) := by rw [step, step, h]
    exact congrArg Prod.snd (src.symm.injective (dst.injective eq))
  have ends (e : E) : G.Uses (src e).2 (dst e).2 e := by
    change SameUndirEdge (atEnd false e).2 (atEnd true e).2 _ _
    cases h : (p e).2 <;> simp [atEnd, h, SameUndirEdge]
  have trace (c : Fin k) : SingleOrbit (Equiv.ofBijective _ (nb c)) := by
    intro f hf a b
    let g (x : V) := decide (f x = f b)
    have constant := one c g (by
      intro e he
      have pe : (c, (src e).2) = src e := Prod.ext he.symm rfl
      have move : next c (src e).2 = (dst e).2 := by
        unfold next
        rw [pe, Equiv.symm_apply_apply]
      have eq : f (dst e).2 = f (src e).2 := move ▸
        (show f (next c (src e).2) = f (src e).2 from hf _)
      have same : g (dst e).2 = g (src e).2 := by unfold g; rw [eq]
      rcases ends e with ⟨h, l⟩ | ⟨h, l⟩
      · rw [← h, ← l, same]
      · rw [← h, ← l, same]) a b
    simpa [g] using constant
  let P : FactorPlan G k :=
    { next := fun c => Equiv.ofBijective _ (nb c)
      edge := src.symm
      uses := by
        intro c x
        have h := ends (src.symm (c, x))
        rw [Equiv.apply_symm_apply, step] at h
        exact h
      connected := trace }
  exact P.tours hn

namespace Grid

abbrev Row (w : ℕ) := Fin 3 → Fin w → Ink 3

variable {m w : ℕ}

def paint (P : ℕ → Row w) (e : Fin 3 × Cell m w) : Ink 3 :=
  P e.2.1.val e.1 e.2.2

def turn {m : ℕ} (φ : Fin w → Fin w) (j : ℕ) (x : Fin w) :=
  if j + 1 < m then x else φ x

def back (x : Fin w) : Fin w :=
  ⟨if x.val = 0 then w - 1 else x.val - 1, by have := x.isLt; split_ifs <;> omega⟩

theorem next_back (x : Fin w) : cycNext (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt) (back x) = x := by
  apply Fin.ext
  change ((if x.val = 0 then w - 1 else x.val - 1) + 1) % w = x.val
  split
  · rename_i h
    rw [Nat.sub_add_cancel (by omega : 1 ≤ w), Nat.mod_self, h]
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ x.val), Nat.mod_eq_of_lt x.isLt]

def Fits (R : Row w) (x : Fin w) (incoming : Ink 3) (u : Ink 3) : Prop :=
  R 0 x = u ∨ R 1 x = u ∨ R 2 x = u ∨
    reverseInk (R 0 (back x)) = u ∨ reverseInk (R 1 (back x)) = u ∨
    reverseInk incoming = u

def Weld (m : ℕ) (φ : Fin w → Fin w) (P : ℕ → Row w) : Prop :=
  ∀ j < m, ∀ h u, Fits (P ((j + 1) % m)) (turn (m := m) φ j h) (P j 2 h) u

variable (hm : 2 ≤ m) (hw : 3 ≤ w)

include hm hw in
theorem weld_hits {φ : Fin w → Fin w} (onto : Function.Surjective φ)
    {P : ℕ → Row w} (ok : Weld m φ P) :
    ∀ x u, Hits (graph hm hw φ) (paint P) x u := by
  rintro ⟨j, x⟩ u
  let i := back j
  have eq : cycNext (by omega) i = j := next_back j
  have surj : Function.Surjective (turn (m := m) φ i.val) := by
    intro a
    unfold turn
    by_cases h : i.val + 1 < m
    · exact ⟨a, ite_eq_left h⟩
    · obtain ⟨b, hb⟩ := onto a
      exact ⟨b, (ite_eq_right h).trans hb⟩
  obtain ⟨y, hy⟩ := surj x
  have h := ok i.val i.isLt y u
  have hj : (i.val + 1) % m = j.val := congrArg Fin.val eq
  rw [hj, hy] at h
  rcases h with h | h | h | h | h | h
  · exact ⟨(0, j, x), .inl ⟨rfl, h⟩⟩
  · exact ⟨(1, j, x), .inl ⟨rfl, h⟩⟩
  · exact ⟨(2, j, x), .inl ⟨rfl, h⟩⟩
  · exact ⟨(0, j, back x), .inr ⟨Prod.ext rfl (next_back x), h⟩⟩
  · exact ⟨(1, j, back x), .inr ⟨Prod.ext rfl (next_back x), h⟩⟩
  · exact ⟨(2, i, y), .inr ⟨Prod.ext eq hy, h⟩⟩

end Grid

end Alspach8Reg
