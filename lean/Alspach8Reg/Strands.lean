module

public import Alspach8Reg.LocalSurgery

@[expose] public section

namespace Alspach8Reg.Strands

abbrev Row := Bool × Bool × Bool
abbrev Boundary := Row → Row → Prop

/-- A row stores component labels at A, B, C, in that order. False starts on AB. -/
def cap (side : Bool) (x y : Row) : Prop :=
  if side then x.2.1 = x.2.2 ∧ y.2.1 = y.2.2 ∧ x.1 = y.1
  else x.1 = x.2.1 ∧ y.1 = y.2.1 ∧ x.2.2 = y.2.2

def pair (side : Bool) (x y : Row) : Prop :=
  if side then x.2.1 = x.2.2 ∧ y.1 = y.2.1 ∧ x.1 = y.2.2
  else x.1 = x.2.1 ∧ y.2.1 = y.2.2 ∧ x.2.2 = y.1

/-- Existence is the new pairing. Uniqueness rules out a closed interior component,
since such a component could independently receive either Boolean label. -/
def Join (P Q R : Boundary) : Prop :=
  (∀ x z, R x z ↔ ∃ y, P x y ∧ Q y z) ∧
    ∀ x z y y', P x y → Q y z → P x y' → Q y' z → y = y'

theorem two (b : Bool) : Join (cap b) (cap (!b)) (pair b) := by
  constructor
  · intro x z
    cases b
    · constructor
      · rintro ⟨a, c, d⟩
        exact ⟨(z.1, z.1, x.2.2), ⟨a, rfl, rfl⟩, d.symm, c, rfl⟩
      · rintro ⟨y, ⟨a, e, f⟩, g, c, h⟩
        exact ⟨a, c, f.trans (g.symm.trans (e.symm.trans h))⟩
    · constructor
      · rintro ⟨a, c, d⟩
        exact ⟨(x.1, x.1, z.2.2), ⟨a, d, rfl⟩, rfl, c, rfl⟩
      · rintro ⟨y, ⟨a, e, f⟩, g, c, h⟩
        exact ⟨a, c, f.trans (g.trans (e.trans h))⟩
  · rintro x z ⟨a,b',c⟩ ⟨d,e,f⟩
    cases b <;> simp [cap] <;> grind

/-- The three-interface identity also applies after suppressing straight stretches. -/
theorem three (b : Bool) : Join (pair b) (cap b) (cap b) := by
  constructor
  · intro x z
    cases b
    · constructor
      · rintro ⟨a, c, d⟩
        exact ⟨(x.2.2, x.2.2, x.2.2), ⟨a, rfl, rfl⟩, rfl, c, d⟩
      · rintro ⟨y, ⟨a, e, f⟩, g, c, h⟩
        exact ⟨a, c, f.trans (g.trans (e.trans h))⟩
    · constructor
      · rintro ⟨a, c, d⟩
        exact ⟨(x.1, x.1, x.1), ⟨a, rfl, rfl⟩, rfl, c, d⟩
      · rintro ⟨y, ⟨a, e, f⟩, g, c, h⟩
        exact ⟨a, c, f.trans (g.symm.trans (e.symm.trans h))⟩
  · rintro x z ⟨a,b',c⟩ ⟨d,e,f⟩
    cases b <;> simp [pair, cap] <;> grind

inductive Trace : List Bool → Boundary → Prop where
  | start (b : Bool) : Trace [b] (cap b)
  | step {w : List Bool} {P R : Boundary} {b : Bool} :
      Trace w P → Join P (cap b) R → Trace (w ++ [b]) R

def word (b : Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => word b n ++ [b, !b]

theorem word_length (b : Bool) (n : ℕ) : (word b n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [word, ih, Nat.mul_succ]

theorem alternate (b : Bool) (n : ℕ) : Trace (word b (n + 1)) (pair b) := by
  induction n with
  | zero => exact .step (.start b) (two b)
  | succ n ih =>
    rw [word]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      Trace.step (Trace.step ih (three b)) (two b)

abbrev EndPt := Fin 6

structure Outside where
  mate : EndPt → EndPt
  inv : Function.Involutive mate
  free : ∀ x, mate x ≠ x

def Joined (M : Outside) (a b c d e f : EndPt) : Prop :=
  ∀ l : EndPt → Bool, (∀ i, l (M.mate i) = l i) →
    l a = l b → l c = l d → l e = l f → ∀ i j, l i = l j

def Full (a b c d e f : EndPt) : Prop :=
  ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e ∨ i = f

theorem no_singleton (M : Outside) (l : EndPt → Bool)
    (hl : ∀ i, l (M.mate i) = l i) {a b c d e f : EndPt} (all : Full a b c d e f)
    (ab : M.mate a ≠ b) (cd : l c = l d) (ef : l e = l f) :
    l a = l c ∨ l a = l e := by
  have h := hl a
  rcases all (M.mate a) with g | g | g | g | g | g
  · exact (M.free a g).elim
  · exact (ab g).elim
  · exact .inl (h.symm.trans (congrArg l g))
  · exact .inl (h.symm.trans ((congrArg l g).trans cd.symm))
  · exact .inr (h.symm.trans (congrArg l g))
  · exact .inr (h.symm.trans ((congrArg l g).trans ef.symm))

theorem glued (M : Outside) {a b c d e f : EndPt} (all : Full a b c d e f)
    (ab : M.mate a ≠ b) (cd : M.mate c ≠ d) (ef : M.mate e ≠ f) :
    Joined M a b c d e f := by
  intro l hl h₁ h₂ h₃ i j
  have u := no_singleton M l hl all ab h₂ h₃
  have v := no_singleton M l hl (show Full c d a b e f by
    intro z; have := all z; tauto) cd h₁ h₃
  have w := no_singleton M l hl (show Full e f a b c d by
    intro z; have := all z; tauto) ef h₁ h₂
  have k (x : EndPt) : l x = l a := by
    have := all x
    grind
  exact (k i).trans (k j).symm

/-- A common pair gives a separate two-terminal component. -/
theorem common (M : Outside) {a b c d e f : EndPt} (h : Joined M a b c d e f)
    (p : EndPt → Bool) (ab : p a = p b) (cd : p c = p d) (ef : p e = p f)
    {x y z : EndPt} (hx : p x ≠ p z) (hp : ∀ i, p i = true ↔ i = x ∨ i = y) :
    M.mate x ≠ y := by
  intro he
  apply hx
  refine h p ?_ ab cd ef x z
  intro i
  have hy : M.mate y = x := he ▸ M.inv x
  apply Bool.eq_iff_iff.mpr
  rw [hp, hp]
  constructor
  · rintro (g | g)
    · exact .inr ((M.inv i).symm.trans ((congrArg M.mate g).trans he))
    · exact .inl ((M.inv i).symm.trans ((congrArg M.mate g).trans hy))
  · rintro (rfl | rfl)
    · exact .inr he
    · exact .inl hy

theorem forced (M : Outside) {a b c d e f : EndPt} (all : Full a b c d e f)
    (h : M.mate a = b) (g : M.mate c = d)
    (ne : e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d) : M.mate e = f := by
  have hb : M.mate b = a := h ▸ M.inv a
  have hd : M.mate d = c := g ▸ M.inv c
  have he := M.free e
  have hi := M.inv e
  have := all (M.mate e)
  grind

theorem adaptive (M : Outside) (h : Joined M 0 1 2 3 4 5) :
    Joined M 0 2 3 5 4 1 ∨ Joined M 2 4 1 3 0 5 := by
  have a : M.mate 0 ≠ 1 := common M h (fun i => decide (i = 0 ∨ i = 1)) rfl rfl rfl
    (z := 2) (by decide) (by simp)
  have b : M.mate 2 ≠ 3 := common M h (fun i => decide (i = 2 ∨ i = 3)) rfl rfl rfl
    (z := 0) (by decide) (by simp)
  have c : M.mate 4 ≠ 5 := common M h (fun i => decide (i = 4 ∨ i = 5)) rfl rfl rfl
    (z := 0) (by decide) (by simp)
  by_cases left : M.mate 0 ≠ 2 ∧ M.mate 3 ≠ 5 ∧ M.mate 4 ≠ 1
  · exact .inl (glued M (by unfold Full; decide) left.1 left.2.1 left.2.2)
  right
  have h₁ : M.mate 0 = 2 → M.mate 1 = 3 → M.mate 4 = 5 :=
    fun p q => forced M (by unfold Full; decide) p q (by decide)
  have h₂ : M.mate 3 = 5 → M.mate 2 = 4 → M.mate 0 = 1 :=
    fun p q => forced M (by unfold Full; decide) p q (by decide)
  have h₃ : M.mate 4 = 1 → M.mate 0 = 5 → M.mate 2 = 3 :=
    fun p q => forced M (by unfold Full; decide) p q (by decide)
  have inv := M.inv
  unfold Function.Involutive at inv
  apply glued M (by unfold Full; decide) <;> grind

end Alspach8Reg.Strands

namespace Alspach8Reg
open Strands

def ThreeStrands : Prop :=
  (∀ (b : Bool) (n : ℕ), (word b (n + 1)).length = 2 * (n + 1) ∧
    Trace (word b (n + 1)) (pair b) ∧ Join (pair b) (cap b) (cap b)) ∧
  (∀ M, Joined M 0 1 2 3 4 5 → Joined M 0 2 3 5 4 1 ∨ Joined M 2 4 1 3 0 5) ∧
  ∀ M : Outside, M.mate 0 = 1 → M.mate 2 = 3 → M.mate 4 = 5 →
    Joined M 0 2 3 5 4 1 ∧ Joined M 2 4 1 3 0 5

theorem three_strands : ThreeStrands := by
  refine ⟨fun b n => ⟨word_length _ _, alternate b n, three b⟩, adaptive, ?_⟩
  intro M a b c
  have g : M.mate 1 = 0 := a ▸ M.inv 0
  have g' : M.mate 3 = 2 := b ▸ M.inv 2
  constructor <;> apply glued M (by unfold Full; decide) <;> grind

end Alspach8Reg
