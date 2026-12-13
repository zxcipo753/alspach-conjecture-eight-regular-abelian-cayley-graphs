module

public import Alspach8Reg.RungTours

@[expose] public section

namespace Alspach8Reg.QuarticMarking

variable {A : Type} [AddCommGroup A] [Fintype A] (M : QuarticMarking A)

theorem rail_spans {e : Equiv.Perm (Fin 4)} {x b : A} (h₀ : M.inc (e 0) = x)
    (h₁ : M.inc (e 1) = x) (h₂ : M.inc (e 2) = b) (h₃ : M.inc (e 3) = -b) :
    PairSpans b x := by
  have mark (i) : ∃ n m : ℕ, n • b + m • x = M.inc i := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact ⟨0,1,by simp [h₀]⟩
    · exact ⟨0,1,by simp [h₁]⟩
    · exact ⟨1,0,by simp [h₂]⟩
    · have h : -b ∈ cyclicSubgroup b :=
        (cyclicSubgroup b).neg_mem (show b ∈ cyclicSubgroup b from InCycle.refl _)
      obtain ⟨n,hn⟩ := h
      exact ⟨n,0,by rw [zero_smul, add_zero, hn, h₃]⟩
  intro z
  have reach := M.connected 0 z
  induction reach with
  | refl => exact ⟨0,0, by simp⟩
  | tail _ g ih =>
    obtain ⟨i,rfl⟩ := g
    obtain ⟨n,m,he⟩ := ih
    obtain ⟨u,v,h⟩ := mark i
    exact ⟨n+u,m+v,by rw [add_smul,add_smul,add_add_add_comm,he,h]⟩

theorem rail_index {x b : A} (hx : x + x = 0) (span : PairSpans b x) :
    dirIndex b = 1 ∨ dirIndex b = 2 := by
  have pos := index_pos b
  by_contra! h
  have two : 2 < dirIndex b := by omega
  let i : Fin (dirIndex b) := ⟨0,pos⟩
  let j : Fin (dirIndex b) := ⟨2,two⟩
  let a : Fin (addOrderOf b) := ⟨0,addOrderOf_pos b⟩
  have eq : Grid.coord b x (j,a) = Grid.coord b x (i,a) := by
    change 2 • x + orbit b a = 0 • x + orbit b a
    rw [two_nsmul, hx, zero_smul]
  have g : j = i := congrArg Prod.fst ((Grid.coordinates span).1.1 eq)
  exact (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val g)

omit [Fintype A] in
theorem antipode {x b : A} (hx : x + x = 0) (nx : x ≠ 0) (h : Generates b) :
    ∃ m : ℕ, addOrderOf b = 2 * m ∧ x = m • b := by
  obtain ⟨i,hi⟩ := h x
  change i.val • b = x at hi
  have pos : 0 < i.val := by
    by_contra! low
    rw [show i.val = 0 by omega,zero_smul] at hi
    exact nx hi.symm
  have hd : addOrderOf b ∣ 2 * i.val := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
    rw [mul_smul,hi,two_nsmul,hx])
  obtain ⟨j,hj⟩ := hd
  have lt : j < 2 := by
    by_contra! ge
    have := Nat.mul_le_mul_left (addOrderOf b) ge
    omega
  have eq : j = 1 := by
    by_contra ne
    rw [show j = 0 by omega,mul_zero] at hj
    omega
  rw [eq,mul_one] at hj
  exact ⟨i.val,hj.symm,hi.symm⟩

theorem rail_flip {b : A} (even : Even (addOrderOf b)) (a : ℕ) (i : Fin (addOrderOf b)) :
    (a + (cycNext (addOrderOf_pos b) i).val) % 2 ≠ (a + i.val) % 2 := by
  obtain ⟨n,h⟩ := even
  change (a + (i.val + 1) % addOrderOf b) % 2 ≠ _
  by_cases e : i.val + 1 < addOrderOf b
  · rw [Nat.mod_eq_of_lt e]
    omega
  · rw [show i.val + 1 = addOrderOf b by omega,Nat.mod_self]
    omega

theorem two_rails {x b : A} (hx : x + x = 0) (span : PairSpans b x)
    (index : dirIndex b = 2) (even : Even (addOrderOf b)) :
    ∃ p : A → Fin 2, (∀ z, p (z + b) ≠ p z) ∧ ∀ z, p (z + x) ≠ p z := by
  let f := Equiv.ofBijective (Grid.coord b x) (Grid.coordinates span).1
  let p (z : A) : Fin 2 := ⟨((f.symm z).1.val + (f.symm z).2.val) % 2, by omega⟩
  have val (j i) : (p (f (j,i))).val = (j.val + i.val) % 2 := by
    unfold p
    simp only [Equiv.symm_apply_apply]
  refine ⟨p, ?_, ?_⟩
  · intro z he
    obtain ⟨⟨j,i⟩,rfl⟩ := f.surjective z
    have move : f (j,i) + b = f (j,cycNext (addOrderOf_pos b) i) := by
      change j.val • x + orbit b i + b = j.val • x + orbit b _
      rw [add_assoc,orbit_next]
    have eq := congrArg Fin.val he
    rw [move,val,val] at eq
    exact rail_flip even _ i eq
  · intro z he
    obtain ⟨⟨j,i⟩,rfl⟩ := f.surjective z
    let l : Fin (dirIndex b) := ⟨1 - j.val, by omega⟩
    have h : j.val • x + x = l.val • x := by
      rcases (show j.val = 0 ∨ j.val = 1 by omega) with hj | hj
      · change j.val • x + x = (1 - j.val) • x
        rw [hj,zero_smul,zero_add,Nat.sub_zero,one_smul]
      · change j.val • x + x = (1 - j.val) • x
        rw [hj,one_smul,hx,Nat.sub_self,zero_smul]
    have move : f (j,i) + x = f (l,i) := by
      change j.val • x + orbit b i + x = l.val • x + orbit b i
      rw [add_right_comm,h]
    have eq := congrArg Fin.val he
    rw [move,val,val] at eq
    change (1 - j.val + i.val) % 2 = _ at eq
    omega

theorem single_rail {b : A} (gen : Generates b) (even : Even (addOrderOf b)) :
    ∃ p : A → Fin 2, ∀ z, p (z + b) ≠ p z := by
  let f := Equiv.ofBijective (orbit b) ⟨orbit_injective b,gen⟩
  let p (z : A) : Fin 2 := ⟨(0 + (f.symm z).val) % 2, by omega⟩
  refine ⟨p, ?_⟩
  intro z he
  obtain ⟨i,rfl⟩ := f.surjective z
  have h : f i + b = f (cycNext (addOrderOf_pos b) i) := orbit_next b i
  rw [h] at he
  apply rail_flip even 0 i
  have eq := congrArg Fin.val he
  simpa only [p,Equiv.symm_apply_apply] using eq

end Alspach8Reg.QuarticMarking

namespace Alspach8Reg.QuarticMarking

variable {A : Type} [AddCommGroup A] [Fintype A] (M : QuarticMarking A)

theorem mixed_pattern {e : Equiv.Perm (Fin 4)} {x b : A}
    (hx : x + x = 0) (hb : b + b ≠ 0)
    (h₀ : M.inc (e 0) = x) (h₁ : M.inc (e 1) = x)
    (h₂ : M.inc (e 2) = b) (h₃ : M.inc (e 3) = -b) (ok : ¬ M.Exceptional) :
    ∃ p : A → Fin 2, (∀ z, p (z + b) ≠ p z) ∧
      ((∀ z, p (z + x) ≠ p z) ∨ Fintype.card A ≤ 4) := by
  have bad : ¬ ((Fintype.card A = 2 * addOrderOf b ∧ Odd (addOrderOf b)) ∨
      ∃ m : ℕ, 4 ≤ m ∧ Even m ∧ Fintype.card A = 2 * m ∧
        addOrderOf b = 2 * m ∧ x = m • b) :=
    fun h => ok (.inl ⟨x,b,e,h₀,h₁,h₂,h₃,hx,hb,h⟩)
  have span := M.rail_spans h₀ h₁ h₂ h₃
  rcases rail_index hx span with h | h
  · have gen := (index_one _).mp h
    have card := (generates_iff_card _).mp gen
    have nx : x ≠ 0 := fun hz => M.nonzero _ (h₀.trans hz)
    obtain ⟨m,hm,he⟩ := antipode hx nx gen
    obtain ⟨p,alt⟩ := single_rail gen (by rw [hm]; exact ⟨m,by omega⟩)
    refine ⟨p,alt,?_⟩
    rcases Nat.even_or_odd m with even | ⟨u,hu⟩
    · have lt : m < 4 := lt_of_not_ge fun ge =>
        bad (.inr ⟨m,ge,even,card.symm.trans hm,hm,he⟩)
      obtain ⟨u,hu⟩ := even
      exact .inr (by omega)
    · left
      intro z eq
      rw [he] at eq
      have := (rail_period p b alt m z).mp eq
      omega
  · have card : Fintype.card A = 2 * addOrderOf b := by
      have eq := size_index b
      rw [h,Nat.mul_comm] at eq
      exact eq.symm
    rcases Nat.even_or_odd (addOrderOf b) with even | odd
    · obtain ⟨p,alt,flip⟩ := two_rails hx span h even
      exact ⟨p,alt,.inl flip⟩
    · exact (bad (.inl ⟨card,odd⟩)).elim

theorem mixed_tours (number : A ≃ Fin (Fintype.card A)) (hn : 2 ≤ Fintype.card A)
    {e : Equiv.Perm (Fin 4)} {x b : A} (hx : x + x = 0) (hb : b + b ≠ 0)
    (h₀ : M.inc (e 0) = x) (h₁ : M.inc (e 1) = x)
    (h₂ : M.inc (e 2) = b) (h₃ : M.inc (e 3) = -b) (ok : ¬ M.Exceptional) :
    HasEdgeIdKHamiltonDecomp (M.graph number) 2 := by
  obtain ⟨p,alt,cond⟩ := M.mixed_pattern hx hb h₀ h₁ h₂ h₃ ok
  have rev := M.rail_reverse hx hb h₀ h₁ h₂
  have rev' : M.rev (e 3) = e 2 := by rw [← rev,M.involutive]
  refine M.assemble number hn hx h₀ h₁ p ?_ ?_
  · intro c z
    unfold rail
    by_cases g : p z = c
    · rw [ite_eq_left g,rev,h₂,ite_eq_right (by have := alt z; omega : p (z + b) ≠ c)]
    · have back := alt (z + -b)
      rw [neg_add_cancel_right] at back
      rw [ite_eq_right g,rev',h₃,ite_eq_left (by omega : p (z + -b) = c)]
  · intro c f r s
    rcases cond with flip | small
    · exact M.across h₀ h₁ flip c f r s
    · have nx : x ≠ 0 := fun h => M.nonzero _ (h₀.trans h)
      have diff : x ≠ M.inc (rail e p c 0) := by
        unfold rail
        split
        · rw [h₂]
          exact fun h => hb (h ▸ hx)
        · rw [h₃]
          intro eq
          rw [eq,← neg_add] at hx
          exact hb (neg_eq_zero.mp hx)
      exact four_points small hx nx (M.nonzero _) diff f r (by simpa using s 0)

end Alspach8Reg.QuarticMarking
