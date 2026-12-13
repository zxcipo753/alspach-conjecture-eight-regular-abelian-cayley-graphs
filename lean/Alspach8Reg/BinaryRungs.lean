module

public import Alspach8Reg.RailCoordinates

@[expose] public section

namespace Alspach8Reg.QuarticMarking

variable {A : Type} [AddCommGroup A]

def Flat (y t z : A) := z = 0 ∨ z = y ∨ z = t ∨ z = y + t

theorem flat_moves {y t : A} (hy : y + y = 0) (ht : t + t = 0) (z : A) :
    (Flat y t (z + y) ↔ Flat y t z) ∧ (Flat y t (z + t) ↔ Flat y t z) := by
  have a (v : A) (h : Flat y t v) : Flat y t (v + y) := by
    rcases h with rfl | rfl | rfl | rfl
    · rw [zero_add]; exact .inr (.inl rfl)
    · rw [hy]; exact .inl rfl
    · rw [add_comm]; exact .inr (.inr (.inr rfl))
    · rw [add_right_comm,hy,zero_add]; exact .inr (.inr (.inl rfl))
  have b (v : A) (h : Flat y t v) : Flat y t (v + t) := by
    rcases h with rfl | rfl | rfl | rfl
    · rw [zero_add]; exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
    · rw [ht]; exact .inl rfl
    · rw [add_assoc,ht,add_zero]; exact .inr (.inl rfl)
  exact ⟨⟨fun h => by simpa only [add_assoc,hy,add_zero] using a _ h, a z⟩,
    ⟨fun h => by simpa only [add_assoc,ht,add_zero] using b _ h, b z⟩⟩

theorem flat_shift {x y t : A} (hy : y + y = 0) (ht : t + t = 0) (z : A)
    (h : Flat y t x) : Flat y t (z + x) ↔ Flat y t z := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [add_zero]
  · exact (flat_moves hy ht z).1
  · exact (flat_moves hy ht z).2
  · rw [← add_assoc]
    exact (flat_moves hy ht _).2.trans (flat_moves hy ht z).1

variable (M : QuarticMarking A) [Fintype A]

theorem flat_size {x y t : A} {e : Equiv.Perm (Fin 4)} (h₀ : M.inc (e 0) = x)
    (h₁ : M.inc (e 1) = x) (h₂ : M.inc (e 2) = y) (h₃ : M.inc (e 3) = t)
    (hy : y + y = 0) (ht : t + t = 0) (h : Flat y t x) : Fintype.card A ≤ 4 := by
  classical
  let f (z : A) : ℤ := if Flat y t z then 1 else 0
  have same := M.invariant h₀ h₁ f (by intro z; unfold f; rw [flat_shift hy ht z h])
    (by intro z; unfold f; rw [h₂,(flat_moves hy ht z).1])
    (by intro z; unfold f; rw [h₃,(flat_moves hy ht z).2])
  let g : Fin 4 → A := ![0,y,t,y+t]
  have surj : Function.Surjective g := by
    intro z
    have hz : Flat y t z := by
      by_contra hz
      have eq := same z 0
      simp [f,hz,show Flat y t 0 from .inl rfl] at eq
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  exact (Fintype.card_le_of_surjective g surj).trans_eq (Fintype.card_fin _)

theorem flat_pattern {x y t : A} {e : Equiv.Perm (Fin 4)}
    (h₀ : M.inc (e 0) = x) (h₁ : M.inc (e 1) = x) (h₂ : M.inc (e 2) = y)
    (h₃ : M.inc (e 3) = t) (hx : x + x = 0) (hy : y + y = 0) (ht : t + t = 0) :
    ∃ p : A → Fin 2, (∀ z, p (z + y) = p z) ∧ (∀ z, p (z + t) = p z) ∧
      ((∀ z, p (z + x) ≠ p z) ∨ Fintype.card A ≤ 4) := by
  classical
  by_cases inside : Flat y t x
  · exact ⟨fun _ => 0,fun _ => rfl,fun _ => rfl,.inr (M.flat_size h₀ h₁ h₂ h₃ hy ht inside)⟩
  let p (z) : Fin 2 := if Flat y t z then 0 else 1
  have both (z) : Flat y t z ∨ Flat y t (z + x) := by
    have reach := M.connected 0 z
    induction reach with
    | refl => exact .inl (.inl rfl)
    | @tail u v _ step ih =>
      obtain ⟨i,rfl⟩ := step
      obtain ⟨j,rfl⟩ := e.surjective i
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · rw [h₀,add_assoc,hx,add_zero]; exact ih.symm
      · rw [h₁,add_assoc,hx,add_zero]; exact ih.symm
      · rw [h₂,add_right_comm u y x,(flat_moves hy ht u).1,(flat_moves hy ht (u+x)).1]
        exact ih
      · rw [h₃,add_right_comm u t x,(flat_moves hy ht u).2,(flat_moves hy ht (u+x)).2]
        exact ih
  refine ⟨p,fun z => by simp only [p, (flat_moves hy ht z).1],
    fun z => by simp only [p, (flat_moves hy ht z).2],.inl ?_⟩
  intro z
  by_cases hz : Flat y t z
  · have ne : ¬ Flat y t (z + x) := by
      rw [add_comm,flat_shift hy ht x hz]
      exact inside
    simp [p,hz,ne]
  · simp [p,hz,(both z).resolve_left hz]

theorem triple_forbidden {e : Equiv.Perm (Fin 4)} {x y : A} (hx : x + x = 0)
    (hy : y + y = 0) (h₀ : M.inc (e 0) = x) (h₁ : M.inc (e 1) = x)
    (h₂ : M.inc (e 2) = x) (h₃ : M.inc (e 3) = y) (ne : x ≠ y) : M.Exceptional := by
  have nx : x ≠ 0 := fun h => M.nonzero _ (h₀.trans h)
  have ny : y ≠ 0 := fun h => M.nonzero _ (h₃.trans h)
  have small := M.flat_size h₀ h₁ h₂ h₃ hx hy (.inr (.inl rfl))
  let f : Fin 4 → A := ![0,x,y,y+x]
  have nz : y+x ≠ 0 := fun h => ne (add_right_cancel (hx.trans h.symm))
  have n₁ : y+x ≠ x := fun h => ny (add_right_cancel (h.trans (zero_add x).symm))
  have n₂ : y+x ≠ y := fun h => nx (add_left_cancel (h.trans (add_zero y).symm))
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  have large := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at large
  exact .inr ⟨x,y,e,le_antisymm small large,hx,hy,ne,h₀,h₁,h₂,h₃⟩

end Alspach8Reg.QuarticMarking
