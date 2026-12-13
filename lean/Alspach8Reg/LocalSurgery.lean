module

public import Alspach8Reg.Transport

@[expose] public section

namespace Alspach8Reg

/-- A cut at x removes the edge from x to next x. For a square the new edges
join the starts to each other and the ends to each other. A crossed join
instead connects the start of one arc to the end of the other. -/
structure Surgery (V E : Type) where
  next : Equiv.Perm V
  a : E → V
  b : E → V
  square : E → Bool
  distinct : Function.Injective (fun p : E × Bool => if p.2 then b p.1 else a p.1)

namespace Surgery

variable {V E : Type} (D : Surgery V E)

def Fixed {X : Type} (f : V → X) := ∀ x, f (D.next x) = f x

def After (f : V → ℤ) : Prop :=
  (∀ x, (∀ e, x ≠ D.a e ∧ x ≠ D.b e) → f (D.next x) = f x) ∧
  ∀ e, if D.square e then
    f (D.a e) = f (D.b e) ∧ f (D.next (D.a e)) = f (D.next (D.b e))
  else f (D.a e) = f (D.next (D.b e)) ∧ f (D.next (D.a e)) = f (D.b e)

def OneCircuit : Prop := ∀ f : V → ℤ, D.After f → ∀ u v, f u = f v

/-- Connectivity of the initial circuits after identifying the linked pairs. -/
def Spanning (T : Finset E) : Prop :=
  ∀ f : V → ℤ, D.Fixed f → (∀ e ∈ T, f (D.a e) = f (D.b e)) → ∀ u v, f u = f v

/-- Every edge of the tree separates a cut of the original circuits. -/
def Bridge (T : Finset E) (e : E) : Prop :=
  ∃ c : V → Bool, D.Fixed c ∧ c (D.a e) ≠ c (D.b e) ∧
    ∀ j ∈ T, j ≠ e → c (D.a j) = c (D.b j)

def Satisfies (s : V → ℤ) (e : E) : Prop :=
  s (D.a e) = if D.square e then -s (D.b e) else s (D.b e)

def Signs (T : Finset E) (s : V → ℤ) : Prop :=
  D.Fixed s ∧ (∀ x, s x = 1 ∨ s x = -1) ∧ ∀ e ∈ T, D.Satisfies s e

theorem signs_exist (T : Finset E) (tree : ∀ e ∈ T, D.Bridge T e) :
    ∃ s, D.Signs T s := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, fun _ => rfl, fun _ => .inl rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert e T he ih =>
    obtain ⟨s, hs, hv, ok⟩ := ih (by
      intro j hj
      obtain ⟨c, hc, hx, hr⟩ := tree j (Finset.mem_insert_of_mem hj)
      exact ⟨c, hc, hx, fun l hl => hr l (Finset.mem_insert_of_mem hl)⟩)
    by_cases good : D.Satisfies s e
    · refine ⟨s, hs, hv, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact good
      · exact ok j hj
    obtain ⟨c, hc, cut, rest⟩ := tree e (Finset.mem_insert_self _ _)
    refine ⟨fun x => if c x then -s x else s x, ?_, ?_, ?_⟩
    · intro x
      dsimp only
      rw [hc x, hs x]
    · intro x
      dsimp only
      have := hv x
      split <;> omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with hje | hjT
      · subst e
        have ha := hv (D.a j)
        have hb := hv (D.b j)
        unfold Satisfies at good ⊢
        cases h : D.square j <;> cases h₁ : c (D.a j) <;> cases h₂ : c (D.b j) <;>
          simp [h, h₁, h₂] at good cut ⊢ <;> omega
      · have h := rest j (Finset.mem_insert_of_mem hjT) (fun hje => he (hje ▸ hjT))
        have g := ok j hjT
        unfold Satisfies at g ⊢
        dsimp only
        rw [h, g]
        split_ifs <;> simp

def jump (s f : V → ℤ) (x : V) : ℤ := s x * (f (D.next x) - f x)

def flux (s f : V → ℤ) (e : E) : ℤ := D.jump s f (D.a e) + D.jump s f (D.b e)

theorem cancels {f s : V → ℤ} (after : D.After f) (e : E) (ok : D.Satisfies s e) :
    D.flux s f e = 0 := by
  have h := after.2 e
  unfold Satisfies at ok
  unfold flux jump
  cases he : D.square e <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at h ok <;>
    rw [ok, h.1, h.2] <;> ring

variable [Fintype V] [Fintype E]

/-- Weighted changes telescope separately along each old permutation orbit. -/
theorem conservation {s f : V → ℤ} (hs : D.Fixed s) (hf : D.After f) :
    ∑ e, D.flux s f e = 0 := by
  classical
  let p (z : E × Bool) := if z.2 then D.b z.1 else D.a z.1
  have all : ∑ x, D.jump s f x = 0 := by
    have hh (x) : D.jump s f x = s (D.next x) * f (D.next x) - s x * f x := by
      unfold jump
      rw [hs x, mul_sub]
    simp_rw [hh]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp D.next (fun x => s x * f x), sub_self]
  have sub : ∑ x ∈ Finset.univ.image p, D.jump s f x = ∑ x, D.jump s f x := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ h
    have hu : ∀ e, x ≠ D.a e ∧ x ≠ D.b e := by
      intro e
      exact ⟨fun g => h (Finset.mem_image.mpr ⟨(e, false), Finset.mem_univ _, g.symm⟩),
        fun g => h (Finset.mem_image.mpr ⟨(e, true), Finset.mem_univ _, g.symm⟩)⟩
    unfold jump
    rw [hf.1 x hu, sub_self, mul_zero]
  rw [Finset.sum_image (fun _ _ _ _ h => D.distinct h),
    Fintype.sum_prod_type] at sub
  rw [← all, ← sub]
  apply Finset.sum_congr rfl
  intro e _
  simp [flux, add_comm]

theorem one_left {s f : V → ℤ} (hs : D.Fixed s) (hf : D.After f)
    (e : E) (other : ∀ j, j ≠ e → D.flux s f j = 0) : D.flux s f e = 0 := by
  classical
  have h := D.conservation hs hf
  rw [Finset.sum_eq_single e (fun j _ => other j) (fun h => (h (Finset.mem_univ _)).elim)] at h
  exact h

theorem finish (T : Finset E) (span : D.Spanning T) (tree : ∀ e ∈ T, D.Bridge T e)
    {s : V → ℤ} (sign : D.Signs T s) {f : V → ℤ} (after : D.After f)
    (extra : ∀ j ∉ T, f (D.next (D.a j)) = f (D.a j)) : ∀ u v, f u = f v := by
  classical
  have mate (j : E) (h : f (D.next (D.a j)) = f (D.a j)) :
      f (D.next (D.b j)) = f (D.b j) ∧ f (D.a j) = f (D.b j) := by
    have hj := after.2 j
    split at hj <;> omega
  have same (e : E) : f (D.next (D.a e)) = f (D.a e) := by
    by_cases he : e ∈ T
    · obtain ⟨c, hc, cut, rest⟩ := tree e he
      let w (x : V) := if c x = c (D.a e) then s x else 0
      have hw : D.Fixed w := by
        intro x
        unfold w
        rw [hc, sign.1]
      have zero := D.one_left hw after e (by
        intro j hj
        by_cases mem : j ∈ T
        · apply D.cancels after
          have hh := sign.2.2 j mem
          unfold Satisfies at hh ⊢
          unfold w
          rw [rest j mem hj, hh]
          split_ifs <;> simp
        · unfold flux jump
          rw [extra j mem, (mate j (extra j mem)).1]
          ring)
      have hne : s (D.a e) ≠ 0 := by have := sign.2.1 (D.a e); omega
      simpa [flux, jump, w, cut.symm, hne, sub_eq_zero] using zero
    · exact extra e he
  apply span f
  · intro x
    by_cases h : ∀ e, x ≠ D.a e ∧ x ≠ D.b e
    · exact after.1 x h
    obtain ⟨e, he⟩ := not_forall.mp h
    by_cases g : x = D.a e
    · rw [g]; exact same e
    · have g' : x = D.b e := Classical.byContradiction fun h' => he ⟨g, h'⟩
      rw [g']; exact (mate e (same e)).1
  · exact fun e _ => (mate e (same e)).2

end Surgery

def SignTest : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (D : Surgery V E) (T : Finset E),
    D.Spanning T → (∀ e ∈ T, D.Bridge T e) →
    (T = Finset.univ ∨ (∃ e, D.square e = true ∧ e ∉ T ∧
      (∀ j, j ≠ e → j ∈ T) ∧ ¬ ∃ s, D.Signs Finset.univ s)) → D.OneCircuit

theorem sign_test : SignTest := by
  classical
  intro V E _ _ D T span tree h f after
  obtain ⟨s, sign⟩ := D.signs_exist T tree
  apply D.finish T span tree sign after
  intro j hj
  rcases h with rfl | ⟨e, sq, _, rest, bad⟩
  · exact (hj (Finset.mem_univ _)).elim
  have he : j = e := Classical.byContradiction fun g => hj (rest j g)
  subst j
  have fail : ¬ D.Satisfies s e := by
    intro good
    refine bad ⟨s, sign.1, sign.2.1, ?_⟩
    intro j _
    by_cases h : j = e
    · exact h.symm ▸ good
    · exact sign.2.2 j (rest j h)
  have z := D.one_left sign.1 after e (fun j h => D.cancels after j (sign.2.2 j (rest j h)))
  have pair := after.2 e
  simp only [Surgery.Satisfies, sq, ↓reduceIte] at fail pair
  have ne : s (D.a e) + s (D.b e) ≠ 0 := fun h => fail (eq_neg_iff_add_eq_zero.mpr h)
  unfold Surgery.flux Surgery.jump at z
  rw [← pair.1, ← pair.2, ← add_mul] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left ne)

/-- For two initial circuits it suffices that their two cut tails can
be separated by an invariant bit. On one initial circuit the parallel
reference directions make the unique link inconsistent. -/
theorem square_switch {V : Type} [Fintype V] (D : Surgery V Unit) (sq : D.square () = true) :
    (D.Spanning Finset.univ →
      (∃ p : V → Bool, D.Fixed p ∧ p (D.a ()) ≠ p (D.b ())) → D.OneCircuit) ∧
    (D.Spanning ∅ → D.OneCircuit) := by
  constructor
  · rintro span ⟨p,hp,diff⟩
    refine sign_test V Unit D Finset.univ span ?_ (.inl rfl)
    rintro ⟨⟩ _
    exact ⟨p,hp,diff,fun j _ ne => (ne (Subsingleton.elim _ _)).elim⟩
  · intro span
    refine sign_test V Unit D ∅ span (by simp) (.inr ⟨(),sq,by simp,?_,?_⟩)
    · exact fun j ne => (ne (Subsingleton.elim _ _)).elim
    · rintro ⟨f,hf,values,ok⟩
      have eq := span f hf (by simp) (D.a ()) (D.b ())
      have neg := ok () (Finset.mem_univ _)
      unfold Surgery.Satisfies at neg
      simp only [sq, ↓reduceIte] at neg
      have := values (D.a ())
      omega

end Alspach8Reg
