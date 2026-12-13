module

public import Alspach8Reg.StripChoice

@[expose] public section

namespace Alspach8Reg.Strip

open Strands

theorem glue (b : Bool) (n : ℕ) :
    Join (boundary b n) (cap (side b n)) (boundary b (n+1)) := by
  unfold boundary side
  by_cases even : n % 2 = 0
  · simp only [even, show (n + 1) % 2 ≠ 0 by omega, ↓reduceIte]
    exact three b
  · simp only [even, show (n + 1) % 2 = 0 by omega, ↓reduceIte]
    exact two b

theorem flat_boundary (b a : Bool) (n : ℕ) : boundary b n (Flat a) (Flat a) := by
  unfold boundary
  split <;> cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem reduce (b : Bool) (v : ℕ → Row) (n : ℕ) (hn : 0 < n)
    (run : ∀ j < n, cap (side b j) (v j) (v (j+1))) :
    boundary b n (v 0) (v n) ∧
    ∀ a, v 0 = Flat a → v n = Flat a → ∀ i ≤ n, v i = Flat a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      refine ⟨run 0 (by decide),?_⟩
      intro a left right i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact left
      · exact right
    obtain ⟨step,inner⟩ := ih (by omega) (fun i hi => run i (by omega))
    have last := run n (by omega)
    refine ⟨((glue b n).1 _ _).mpr ⟨_,step,last⟩,?_⟩
    intro a left right i hi
    by_cases le : i ≤ n
    · refine inner a left ?_ i le
      rw [left] at step
      rw [right] at last
      exact (glue b n).2 _ _ _ _ step last (flat_boundary b a n) (flat_cap _ a)
    · rw [show i = n+1 by omega,right]

variable {I X : Type} [DecidableEq X] [Fintype I]
  {u : I → Fin 3 → X} {φ : Equiv.Perm X} {b : I → Bool}

def Untouched (u : I → Fin 3 → X) (x : X) :=
  x ∉ Finset.univ.biUnion (piece u)

def Closing (d : ℕ) (φ : Equiv.Perm X) (u : I → Fin 3 → X) (b : I → Bool) : Prop :=
  ∀ g, (∀ i, boundary (b i) d (row u i g) (row u i (g ∘ φ))) →
    (∀ x, Untouched u x → g x = g (φ x)) → ∀ x y, g x = g y

theorem close_even [Fintype X] {d : ℕ} (hd : d % 2 = 0)
    (sep : Separate u) (one : SingleOrbit φ) : ∃ b, Closing d φ u b := by
  obtain ⟨b,hb⟩ := choices sep one Finset.univ
  refine ⟨b,?_⟩
  intro g atPath outside
  apply hb g
  exact ⟨fun i _ => by simpa only [boundary, hd, ↓reduceIte] using atPath i, outside⟩

/-- For one strip and an odd number of steps the boundary pairing is
that of a single square. Its two original arcs are codirected. -/
theorem close_odd [Fintype X] {d : ℕ} (hd : d % 2 ≠ 0)
    {p : Fin 1 → Fin 3 → X} (sep : Separate p) (one : SingleOrbit φ) :
    Closing d φ p (fun _ => false) := by
  let D : Surgery X Unit :=
    { next := φ
      a := fun _ => p 0 0
      b := fun _ => p 0 1
      square := fun _ => true
      distinct := by
        rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩ h
        have ne : p 0 0 ≠ p 0 1 := by
          intro eq
          have bad : ((0 : Fin 1),(0 : Fin 3)) = (0,1) := sep eq
          exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.snd bad)
        cases i <;> cases j
        · rfl
        · exact (ne h).elim
        · exact (ne h.symm).elim
        · rfl }
  have conn := (square_switch D rfl).2 (fun f hf _ => one f hf)
  intro g atPath outside x y
  have h := atPath 0
  simp only [boundary, hd, ↓reduceIte] at h
  change g (p 0 0) = g (p 0 1) ∧ g (φ (p 0 0)) = g (φ (p 0 1)) ∧
    g (p 0 2) = g (φ (p 0 2)) at h
  let f (v : X) : ℤ := if g v then 1 else 0
  have rest (v) (hv : ∀ e, v ≠ D.a e ∧ v ≠ D.b e) : g v = g (φ v) := by
    by_cases free : Untouched p v
    · exact outside v free
    unfold Untouched at free
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (not_not.mp free)
    obtain ⟨j,rfl⟩ := in_piece.mp hi
    rw [Subsingleton.elim i 0] at hv ⊢
    fin_cases j
    · exact ((hv ()).1 rfl).elim
    · exact ((hv ()).2 rfl).elim
    · exact h.2.2
  have eq := conn f (by
    constructor
    · intro v hv
      change f (φ v) = f v
      unfold f
      rw [rest v hv]
    · intro e
      change f (p 0 0) = f (p 0 1) ∧ f (φ (p 0 0)) = f (φ (p 0 1))
      unfold f
      rw [h.1, h.2.1]
      exact ⟨rfl, rfl⟩) x y
  unfold f at eq
  by_cases hx : g x = true <;> by_cases hy : g y = true <;> simp_all

/-- Rows are numbered from zero to d. The exit row is identified with
the first row through the seam permutation. -/
theorem constant {d : ℕ} (hd : 0 < d)
    (chosen : Closing d φ u b)
    (f : ℕ → X → Bool) (seam : ∀ x, f d x = f 0 (φ x))
    (free : ∀ x, Untouched u x → ∀ j < d, f j x = f (j+1) x)
    (trace : ∀ i j, j < d → cap (side (b i) j) (row u i (f j)) (row u i (f (j+1)))) :
    ∀ x y j, j ≤ d → f j x = f 0 y := by
  have agree : f d = f 0 ∘ φ := funext seam
  have fixed (x) (hx : Untouched u x) (j : ℕ) (hj : j ≤ d) : f j x = f 0 x := by
    induction j with
    | zero => rfl
    | succ j ih => exact (free x hx j hj).symm.trans (ih (by omega))
  have run (i) := reduce (b i) (fun j => row u i (f j)) d hd (trace i)
  have all := chosen (f 0) (by
    intro i
    have h := (run i).1
    rwa [agree] at h) (fun x hx => (fixed x hx d le_rfl).symm.trans (seam x))
  intro x y j hj
  by_cases hx : Untouched u x
  · exact (fixed x hx j hj).trans (all x y)
  unfold Untouched at hx
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (not_not.mp hx)
  have left : row u i (f 0) = Flat (f 0 y) :=
    Prod.ext (all _ _) (Prod.ext (all _ _) (all _ _))
  have right : row u i (f d) = Flat (f 0 y) := by
    rw [agree]
    exact Prod.ext (all _ _) (Prod.ext (all _ _) (all _ _))
  have h := (run i).2 _ left right j hj
  obtain ⟨a,rfl⟩ := in_piece.mp hi
  fin_cases a
  · exact congrArg Prod.fst h
  · exact congrArg (fun t : Row => t.2.1) h
  · exact congrArg (fun t : Row => t.2.2) h

end Alspach8Reg.Strip
