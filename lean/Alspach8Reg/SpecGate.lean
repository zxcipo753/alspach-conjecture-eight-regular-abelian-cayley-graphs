module

public import Alspach8Reg.Graphs

@[expose] public section

namespace Alspach8Reg

theorem cycNext_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : i ≠ cycNext (by omega) i := by
  intro h
  have he : i.val = (i.val + 1) % n := congrArg Fin.val h
  by_cases hs : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hs] at he
    omega
  · have hl : i.val + 1 = n := by omega
    rw [hl, Nat.mod_self] at he
    omega

/-- Each horizontal edge is specified in the frame of its own tour. -/
structure RotationBundle (k w N : ℕ) where
  width : 3 ≤ w
  columns : 3 ≤ N
  order : Fin (k - 1) → Equiv.Perm (Fin N)
  shift : Fin (k - 1) → Fin N → Fin w

namespace RotationBundle

variable {k w N : ℕ}

abbrev Id (k w N : ℕ) := (Fin N × Fin w) ⊕ (Fin (k - 1) × Fin N × Fin w)

def graph (B : RotationBundle k w N) : EdgeIdGraph (Fin N × Fin w) (Id k w N) where
  ends
    | .inl (x, y) => ((x, y), (x, cycNext (lt_of_lt_of_le (by decide : 0 < 3) B.width) y))
    | .inr (c, i, y) =>
      ((B.order c i, y), (B.order c (cycNext (lt_of_lt_of_le (by decide : 0 < 3) B.columns) i),
        ⟨(y.val + (B.shift c i).val) % w, Nat.mod_lt _ (lt_of_lt_of_le
          (by decide : 0 < 3) B.width)⟩))
  no_loops := by
    rintro (⟨x, y⟩ | ⟨c, i, y⟩) h
    · exact cycNext_ne (le_trans (by decide : 2 ≤ 3) B.width) y (congrArg Prod.snd h)
    · exact cycNext_ne (le_trans (by decide : 2 ≤ 3) B.columns) i
        ((B.order c).injective (congrArg Prod.fst h))

def count (B : RotationBundle k w N) (j : Fin (k - 1)) : ℕ :=
  Nat.gcd w (∑ i, (B.shift j i).val)

end RotationBundle

def HasRotationBundleDecomp (k w N : ℕ) : Prop :=
  ∀ B : RotationBundle k w N, HasEdgeIdKHamiltonDecomp B.graph k

def BFM89Hypothesis : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : SimpleCayley A 4),
    HasSimpleKHamiltonDecomp (CayleyAdj S.gens) 2

def WLK09Hypothesis : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A], Odd (Fintype.card A) →
    ∀ S : SimpleCayley A 6, HasSimpleKHamiltonDecomp (CayleyAdj S.gens) 3

def PW26SexticHypothesis : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A], Even (Fintype.card A) →
    ∀ S : SimpleCayley A 6, HasSimpleKHamiltonDecomp (CayleyAdj S.gens) 3

/-- The product input only applies to simple factors. For positive r the ceiling
of s/r is (s+r-1)/r in natural arithmetic. -/
def Stong91Hypothesis : Prop :=
  ∀ (V W E F : Type) [Fintype V] [Fintype W] [Fintype E] [Fintype F]
    (G : EdgeIdGraph V E) (H : EdgeIdGraph W F) (r s : ℕ),
    G.IsSimple → H.IsSimple → 1 ≤ r → r ≤ s →
    (s ≤ 3 * r ∨ 3 ≤ r ∨ Even (Fintype.card V) ∨
      6 * ((s + r - 1) / r) - 3 ≤ Fintype.card W) →
    HasEdgeIdKHamiltonDecomp G r → HasEdgeIdKHamiltonDecomp H s →
    HasEdgeIdKHamiltonDecomp (G.box H) (r + s)

def IsOrderFourParityException (A : Type) [AddCommGroup A] [Fintype A]
    (L : LabelledOrdinaryCayley A 3) : Prop :=
  ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ Coincident (L.dirs i) (L.dirs j) ∧
    addOrderOf (L.dirs i) = 4 ∧
    ∃ m r : ℕ, m = Fintype.card A / addOrderOf (L.dirs i) ∧ 3 ≤ m ∧ r < 4 ∧
      m • L.dirs l = r • L.dirs i ∧ m % 2 ≠ r % 2

/-- Bounded consequences of the octic catalogues. Each field asks for
tours on finite ranges of group orders or bundle dimensions. These fields
do not provide the reduction of an arbitrary presentation to those ranges. -/
structure Alspach8RegFiniteCerts : Prop where
  small : ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : EightRegCayley A),
    9 ≤ Fintype.card A → Fintype.card A ≤ 16 → HasFourHamiltonDecomp A S
  binary : ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : EightRegCayley A),
    (∀ i, S.gens i + S.gens i = 0) →
    (Fintype.card A = 32 ∨ Fintype.card A = 64 ∨ Fintype.card A = 128) →
    HasFourHamiltonDecomp A S
  census : ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : EightRegCayley A),
    17 ≤ Fintype.card A → Fintype.card A ≤ 64 → HasFourHamiltonDecomp A S
  compact : ∀ w N, (w = 4 ∨ w = 6 ∨ w = 8) → 13 ≤ N → N ≤ 76 →
    HasRotationBundleDecomp 4 w N
  direct : ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : EightRegCayley A),
    64 < Fintype.card A → Fintype.card A ≤ 14 * 7 ^ 4 →
    (∀ i, S.gens i + S.gens i ≠ 0 ∧ Fintype.card A / addOrderOf (S.gens i) ≤ 7) →
    HasFourHamiltonDecomp A S

namespace SpecGate

def alspach_eight_regular : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : SimpleCayley A 8), HasSimpleKHamiltonDecomp (CayleyAdj S.gens) 4

def alspach_higher_even_valencies : Prop :=
  ∀ (k : ℕ), 4 ≤ k →
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A],
    (∀ p : ℕ, Nat.Prime p → p ∣ Fintype.card A → 9 * (k - 2) + 1 ≤ p) →
      ∀ L : LabelledOrdinaryCayley A k, HasEdgeIdKHamiltonDecomp (labelledEdgeGraph A L.dirs) k

def collision_quotient : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (L : LabelledOrdinaryCayley A 3), (¬ IsOrderFourParityException A L) →
    HasEdgeIdKHamiltonDecomp (labelledEdgeGraph A L.dirs) 3

end SpecGate

end Alspach8Reg
