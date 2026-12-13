module

public import Alspach8Reg.MatchingPair
public import Alspach8Reg.RungColours

@[expose] public section

namespace Alspach8Reg.QuarticMarking

variable {A : Type} [AddCommGroup A] [Fintype A] (M : QuarticMarking A)

def rung (e : Equiv.Perm (Fin 4)) (c : Fin 2) := e (if c = 0 then 0 else 1)

def rail (e : Equiv.Perm (Fin 4)) (p : A → Fin 2) (c : Fin 2) (v : A) :=
  e (if p v = c then 2 else 3)

def rungPair (e : Equiv.Perm (Fin 4)) (p : A → Fin 2) (i : Bool) (c : Fin 2) (v : A) :=
  if i then rail e p c v else rung e c

omit [AddCommGroup A] [Fintype A] in
theorem local_pair (e : Equiv.Perm (Fin 4)) (p : A → Fin 2) (v : A) :
    Function.Bijective (fun z : Bool × Fin 2 => rungPair e p z.1 z.2 v) := by
  let f (a : Fin 2) (z : Bool × Fin 2) : Fin 4 :=
    if z.1 then (if a = z.2 then 2 else 3) else (if z.2 = 0 then 0 else 1)
  have bij : ∀ a : Fin 2, Function.Bijective (f a) := by
    unfold Function.Bijective Function.Injective Function.Surjective f
    decide
  have eq : (fun z : Bool × Fin 2 => rungPair e p z.1 z.2 v) = e ∘ f (p v) := by
    funext z
    rcases z with ⟨i,c⟩
    cases i <;> rfl
  rw [eq]
  exact e.bijective.comp (bij _)

omit [Fintype A] in
theorem invariant {e : Equiv.Perm (Fin 4)} {x : A} (h₀ : M.inc (e 0) = x)
    (h₁ : M.inc (e 1) = x) (f : A → ℤ) (r : ∀ z, f (z + x) = f z)
    (a : ∀ z, f (z + M.inc (e 2)) = f z)
    (b : ∀ z, f (z + M.inc (e 3)) = f z) : ∀ v w, f v = f w := by
  intro v w
  have reach := M.connected v w
  induction reach with
  | refl => rfl
  | @tail y z _ step ih =>
    obtain ⟨i,rfl⟩ := step
    obtain ⟨j,rfl⟩ := e.surjective i
    apply ih.trans
    symm
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [h₀]; exact r _
    · rw [h₁]; exact r _
    · exact a _
    · exact b _

omit [Fintype A] in
/-- If the rail choice changes at the opposite end of the rung, invariance
under one colour already implies invariance under both rail directions. -/
theorem across {e : Equiv.Perm (Fin 4)} {x : A} (h₀ : M.inc (e 0) = x)
    (h₁ : M.inc (e 1) = x) {p : A → Fin 2} (flip : ∀ z, p (z + x) ≠ p z)
    (c : Fin 2) (f : A → ℤ) (r : ∀ z, f (z + x) = f z)
    (s : ∀ z, f (z + M.inc (rail e p c z)) = f z) : ∀ v w, f v = f w := by
  have both (z) : f (z + M.inc (e 2)) = f z ∧ f (z + M.inc (e 3)) = f z := by
    have left := s z
    have right := s (z + x)
    rw [add_right_comm, r, r] at right
    unfold rail at left right
    have := flip z
    by_cases he : p z = c
    · rw [ite_eq_left he] at left
      rw [ite_eq_right (by omega : p (z + x) ≠ c)] at right
      exact ⟨left,right⟩
    · rw [ite_eq_right he] at left
      rw [ite_eq_left (by omega : p (z + x) = c)] at right
      exact ⟨right,left⟩
  exact M.invariant h₀ h₁ f r (fun z => (both z).1) (fun z => (both z).2)

theorem four_points {x y : A} (small : Fintype.card A ≤ 4)
    (hx : x + x = 0) (nx : x ≠ 0) (ny : y ≠ 0) (diff : x ≠ y)
    (f : A → ℤ) (r : ∀ z, f (z + x) = f z) (he : f y = f 0) : ∀ v w, f v = f w := by
  let t : Fin 4 → A := ![0,x,y,y+x]
  have neq : y + x ≠ 0 := fun h => diff (add_right_cancel (hx.trans h.symm))
  have n₁ : y + x ≠ x := fun h => ny (add_right_cancel (h.trans (zero_add x).symm))
  have n₂ : y + x ≠ y := fun h => nx (add_left_cancel (h.trans (add_zero y).symm))
  have inj : Function.Injective t := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [t] <;> grind
  have size := Fintype.card_le_of_injective t inj
  rw [Fintype.card_fin] at size
  have onto := (bijective_of_injection t ⟨inj, (Fintype.card_fin _).trans
    (le_antisymm size small)⟩).2
  have all (z) : f z = f 0 := by
    obtain ⟨i,rfl⟩ := onto z
    fin_cases i
    · rfl
    · simpa [t] using r 0
    · exact he
    · exact (r y).trans he
  exact fun v w => (all v).trans (all w).symm

theorem assemble (number : A ≃ Fin (Fintype.card A)) (hn : 2 ≤ Fintype.card A)
    {e : Equiv.Perm (Fin 4)} {x : A} (hx : x + x = 0) (h₀ : M.inc (e 0) = x)
    (h₁ : M.inc (e 1) = x) (p : A → Fin 2)
    (turn : ∀ c z, M.rev (rail e p c z) = rail e p c (z + M.inc (rail e p c z)))
    (conn : ∀ c (f : A → ℤ), (∀ z, f (z + x) = f z) →
      (∀ z, f (z + M.inc (rail e p c z)) = f z) → ∀ v w, f v = f w) :
    HasEdgeIdKHamiltonDecomp (M.graph number) 2 := by
  have rungX (c) : M.inc (rung e c) = x := by unfold rung; split <;> assumption
  refine M.pair_tours number hn (rungPair e p) (local_pair e p) ?_ ?_
  · intro i c z
    cases i
    · exact (M.fixed (rung e c)).mpr (by rw [rungX,hx])
    · exact turn c z
  · intro c f h
    apply conn c f
    · intro z
      rw [← rungX c]
      exact h false z
    · exact h true

end Alspach8Reg.QuarticMarking
