module

public import Alspach8Reg.Flags

@[expose] public section

namespace Alspach8Reg

namespace MatchingPair

variable {V : Type}

def flip (z : V × Bool) : V × Bool := (z.1, !z.2)

/-- A walk alternating two perfect matchings cannot return to its base
vertex with the opposite phase. Remove the first and last steps together. -/
theorem no_reverse (p : Equiv.Perm (V × Bool)) (ne : ∀ z, (p z).1 ≠ z.1)
    (rev : ∀ z, p (flip (p z)) = flip z) (n : ℕ) (z : V × Bool) :
    p^[n] z ≠ flip z := by
  induction n using Nat.strong_induction_on generalizing z with
  | h n ih =>
    match n with
    | 0 =>
      rcases z with ⟨x,b⟩
      cases b <;> simp [flip]
    | 1 => exact fun h => ne z (by simpa [flip] using congrArg Prod.fst h)
    | n + 2 =>
      intro h
      apply ih n (by omega) (p z)
      apply p.injective
      rw [rev, ← Function.iterate_succ_apply p, ← Function.iterate_succ_apply' p]
      exact h

theorem orient [Fintype V] (s : Bool → V → V) (a : V)
    (fixed : ∀ i x, s i x ≠ x) (inv : ∀ i x, s i (s i x) = x)
    (connected : ∀ f : V → ℤ, (∀ i x, f (s i x) = f x) → ∀ x y, f x = f y) :
    ∃ q : V → Bool, ∀ i x, q (s i x) = !q x := by
  classical
  let p : Equiv.Perm (V × Bool) :=
    { toFun := fun z => (s z.2 z.1, !z.2)
      invFun := fun z => (s (!z.2) z.1, !z.2)
      left_inv := by rintro ⟨x,b⟩; simp [inv]
      right_inv := by rintro ⟨x,b⟩; simp [inv] }
  have ne (z) : (p z).1 ≠ z.1 := fixed _ _
  have rev (z) : p (flip (p z)) = flip z := by
    rcases z with ⟨x,b⟩
    change (s (!(!b)) (s b x), !(!(!b))) = (x,!b)
    simp [inv]
  let hit (z : V × Bool) : Prop := ∃ n : ℕ, p^[n] (a,false) = z
  have move (z) : hit (p z) ↔ hit z := by
    constructor
    · rintro ⟨_ | n,h⟩
      · obtain ⟨_ | n, hn, he⟩ := SingleOrbit.return_time p (a,false)
        · omega
        · exact ⟨n, p.injective (by rw [← Function.iterate_succ_apply' p, he]; exact h)⟩
      · exact ⟨n, p.injective (by rw [← Function.iterate_succ_apply' p]; exact h)⟩
    · rintro ⟨n,rfl⟩
      exact ⟨n + 1, Function.iterate_succ_apply' _ _ _⟩
  have one (z) : hit z → ¬ hit (flip z) := by
    rintro ⟨n,hn⟩ ⟨m,hm⟩
    have aux (u v : ℕ) (y : V × Bool) (le : u ≤ v) (hu : p^[u] (a,false) = y)
        (hv : p^[v] (a,false) = flip y) : False := by
      apply no_reverse p ne rev (v - u) y
      rw [← hu, ← Function.iterate_add_apply, Nat.sub_add_cancel le, hu, hv]
    rcases le_total n m with le | le
    · exact aux n m z le hn hm
    · exact aux m n (flip z) le hm (by simpa [flip] using hn)
  have step (i x) : hit (s i x,!i) ↔ hit (x,i) := move (x,i)
  let seen (x : V) := hit (x,false) ∨ hit (x,true)
  have stable (i x) : seen (s i x) ↔ seen x := by
    have a₁ := step i x
    have a₂ := step i (s i x)
    rw [inv] at a₂
    cases i <;> simp at a₁ a₂ <;> unfold seen <;> tauto
  have all (x) : seen x := by
    have ha : seen a := .inl ⟨0,rfl⟩
    have h := connected (fun z => if seen z then 1 else 0) (by intro i y; simp only [stable]) x a
    by_contra hx
    simp [ha,hx] at h
  have comp (x) : hit (x,false) ↔ ¬ hit (x,true) :=
    ⟨one (x,false), fun h => (all x).resolve_right h⟩
  refine ⟨fun x => decide (hit (x,true)), ?_⟩
  intro i x
  cases i
  · have h : hit (s false x,true) ↔ ¬ hit (x,true) := (step false x).trans (comp _)
    simp [h]
  · have h : hit (x,true) ↔ ¬ hit (s true x,true) :=
      (step true x).symm.trans (comp _)
    simp [h]

end MatchingPair

namespace QuarticMarking

variable {A : Type} [AddCommGroup A] [Fintype A] (M : QuarticMarking A)

/-- The two matching numbers at a vertex are used once each, in opposite
directions. The two copies in a digon work with the same argument. -/
theorem pair_tours (number : A ≃ Fin (Fintype.card A)) (hn : 2 ≤ Fintype.card A)
    (d : Bool → Fin 2 → A → Fin 4)
    (localMarks : ∀ z, Function.Bijective (fun t : Bool × Fin 2 => d t.1 t.2 z))
    (reverse : ∀ i c z, M.rev (d i c z) = d i c (z + M.inc (d i c z)))
    (conn : ∀ c (f : A → ℤ), (∀ i z, f (z + M.inc (d i c z)) = f z) → ∀ x y, f x = f y) :
    HasEdgeIdKHamiltonDecomp (M.graph number) 2 := by
  let s (c : Fin 2) (i : Bool) (z : A) := z + M.inc (d i c z)
  have inv (c i z) : s c i (s c i z) = z := by
    unfold s
    rw [← reverse, M.back_step]
  have ne (c i z) : s c i z ≠ z :=
    fun h => M.nonzero _ (add_left_cancel (h.trans (add_zero z).symm))
  choose q hq using fun c => MatchingPair.orient (s c) 0 (ne c) (inv c) (conn c)
  let o (c z) := d (q c z) c z
  let b (c z) := d (!(q c z)) c z
  refine M.weave number hn o b ?_ ?_ ?_
  · intro z
    let a : Bool × Fin 2 ≃ Bool × Fin 2 :=
      { toFun := fun t => (if t.1 then !q t.2 z else q t.2 z, t.2)
        invFun := fun t => (decide (t.1 ≠ q t.2 z), t.2)
        left_inv := by rintro ⟨i,c⟩; cases i <;> cases h : q c z <;> simp [h]
        right_inv := by rintro ⟨i,c⟩; cases i <;> cases h : q c z <;> simp [h] }
    have eq : (fun t : Bool × Fin 2 => if t.1 then b t.2 z else o t.2 z) =
        (fun t : Bool × Fin 2 => d t.1 t.2 z) ∘ a := by
      funext t
      rcases t with ⟨i,c⟩
      cases i <;> rfl
    rw [eq]
    exact (localMarks z).comp a.bijective
  · intro c z
    change M.rev (d (q c z) c z) = d (!q c (s c (q c z) z)) c (s c (q c z) z)
    rw [hq, Bool.not_not]
    exact reverse _ _ _
  · intro c f h
    apply conn c f
    intro i z
    change f (s c i z) = f z
    by_cases eq : q c z = i
    · rw [← eq]
      exact h z
    · have ht : q c (s c i z) = i := by
        rw [hq]
        exact (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ eq
      have hs : f (s c (q c (s c i z)) (s c i z)) = f (s c i z) := h _
      rw [ht,inv] at hs
      exact hs.symm

end QuarticMarking

end Alspach8Reg
