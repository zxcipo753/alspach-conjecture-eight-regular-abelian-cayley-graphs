module

public import Alspach8Reg.BinaryRungs

@[expose] public section

namespace Alspach8Reg.QuarticMarking

variable {A : Type} [AddCommGroup A] [Fintype A] (M : QuarticMarking A)

theorem binary_tours (number : A ≃ Fin (Fintype.card A)) (hn : 2 ≤ Fintype.card A)
    {e : Equiv.Perm (Fin 4)} {x y t : A} (hx : x + x = 0) (hy : y + y = 0)
    (ht : t + t = 0) (h₀ : M.inc (e 0) = x) (h₁ : M.inc (e 1) = x)
    (h₂ : M.inc (e 2) = y) (h₃ : M.inc (e 3) = t) (ok : ¬ M.Exceptional) :
    HasEdgeIdKHamiltonDecomp (M.graph number) 2 := by
  obtain ⟨p,py,pt,cond⟩ := M.flat_pattern h₀ h₁ h₂ h₃ hx hy ht
  have rev₂ := (M.fixed (e 2)).mpr (by rw [h₂,hy])
  have rev₃ := (M.fixed (e 3)).mpr (by rw [h₃,ht])
  refine M.assemble number hn hx h₀ h₁ p ?_ ?_
  · intro c z
    unfold rail
    by_cases eq : p z = c
    · rw [ite_eq_left eq,rev₂,h₂,py,ite_eq_left eq]
    · rw [ite_eq_right eq,rev₃,h₃,pt,ite_eq_right eq]
  · intro c f r s
    by_cases same : y = t
    · have all (z) : f (z + y) = f z := by
        have eq : M.inc (rail e p c z) = y := by
          unfold rail
          split
          · exact h₂
          · exact h₃.trans same.symm
        rw [← eq]
        exact s _
      exact M.invariant h₀ h₁ f r (by rw [h₂]; exact all) (by rw [h₃,← same]; exact all)
    have xy : x ≠ y := fun g =>
      ok (M.triple_forbidden hx ht h₀ h₁ (h₂.trans g.symm) h₃ (fun h => same (g.symm.trans h)))
    have xt : x ≠ t := by
      intro g
      let a := (Equiv.swap (2 : Fin 4) 3).trans e
      have a₀ : a 0 = e 0 := rfl
      have a₁ : a 1 = e 1 := rfl
      have a₂ : a 2 = e 3 := rfl
      have a₃ : a 3 = e 2 := rfl
      exact ok (M.triple_forbidden (e := a) hx hy (by rw [a₀,h₀]) (by rw [a₁,h₁])
        (by rw [a₂,h₃,g]) (by rw [a₃,h₂]) xy)
    rcases cond with flip | small
    · exact M.across h₀ h₁ flip c f r s
    · have nx : x ≠ 0 := fun h => M.nonzero _ (h₀.trans h)
      have diff : x ≠ M.inc (rail e p c 0) := by
        unfold rail
        split
        · rwa [h₂]
        · rwa [h₃]
      exact four_points small hx nx (M.nonzero _) diff f r (by simpa using s 0)

omit [Fintype A] in
theorem repeat_fixed {i j : Fin 4} (ne : i ≠ j) (eq : M.inc i = M.inc j)
    (fixed : ∃ l, M.inc l + M.inc l = 0) : M.inc i + M.inc i = 0 := by
  obtain ⟨l,hl⟩ := fixed
  by_contra bad
  have nz : M.inc i ≠ -M.inc i := fun h => bad (eq_neg_iff_add_eq_zero.mp h)
  have ij : i ≠ M.rev j := by
    intro h
    exact nz ((congrArg M.inc h).trans ((M.neg j).trans (congrArg Neg.neg eq.symm)))
  have ji : j ≠ M.rev i := fun h => nz (eq.trans ((congrArg M.inc h).trans (M.neg i)))
  have ii : i ≠ M.rev i := fun h => bad ((M.fixed i).mp h.symm)
  have jj : j ≠ M.rev j := fun h => bad (by rw [eq]; exact (M.fixed j).mp h.symm)
  have rr := M.rev.injective.ne ne
  have self := (M.fixed l).mpr hl
  have li : l ≠ i := by intro h; subst l; exact ii self.symm
  have lj : l ≠ j := by intro h; subst l; exact jj self.symm
  have lu : l ≠ M.rev i := fun h => li (M.rev.injective (self.trans h))
  have lv : l ≠ M.rev j := fun h => lj (M.rev.injective (self.trans h))
  omega

theorem repeated_tours (number : A ≃ Fin (Fintype.card A)) (hn : 2 ≤ Fintype.card A)
    (rep : ¬ Function.Injective M.inc) (fixed : ∃ i, M.inc i + M.inc i = 0)
    (ok : ¬ M.Exceptional) : HasEdgeIdKHamiltonDecomp (M.graph number) 2 := by
  unfold Function.Injective at rep
  push Not at rep
  obtain ⟨i,j,eq,ne⟩ := rep
  let a := Equiv.swap (0 : Fin 4) i
  let e := a.trans (Equiv.swap (a 1) j)
  have h : a 0 = i := Equiv.swap_apply_left _ _
  have he : e 0 = i := by
    rw [show e 0 = Equiv.swap (a 1) j (a 0) from rfl,h]
    exact Equiv.swap_apply_of_ne_of_ne (by rw [← h]; exact a.injective.ne (by decide)) ne
  have he' : e 1 = j := Equiv.swap_apply_left _ _
  have hx := M.repeat_fixed ne eq fixed
  have h₀ := congrArg M.inc he
  have h₁ := (congrArg M.inc he').trans eq.symm
  by_cases hb : M.inc (e 2) + M.inc (e 2) = 0
  · have ht : M.inc (e 3) + M.inc (e 3) = 0 := by
      by_contra bad
      let f := (Equiv.swap (2 : Fin 4) 3).trans e
      have rev : M.rev (e 3) = e 2 := M.rail_reverse (e := f) hx bad h₀ h₁ rfl
      have g : M.rev (e 2) = e 2 := (M.fixed _).mpr hb
      exact (e.injective.ne (by decide : (3 : Fin 4) ≠ 2))
        (M.rev.injective (rev.trans g.symm))
    exact M.binary_tours number hn hx hb ht h₀ h₁ rfl rfl ok
  · have rev := M.rail_reverse hx hb h₀ h₁ rfl
    have h₃ : M.inc (e 3) = -M.inc (e 2) := by rw [← rev,M.neg]
    exact M.mixed_tours number hn hx hb h₀ h₁ rfl h₃ ok

end Alspach8Reg.QuarticMarking
