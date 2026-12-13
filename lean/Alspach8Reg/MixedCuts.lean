module

public import Alspach8Reg.ReadTours

@[expose] public section

namespace Alspach8Reg.Grid

variable {m w : ℕ} (hm : 2 ≤ m) (hw : 3 ≤ w)

def passage (e : Fin 3 × Cell 3 w) : ZMod 2 := if e.1 = 2 then 1 else 0

/-- Deleting one of the three interfaces makes the row graph bipartite.
The middle row of the resulting path is the unique row off the deleted edge. -/
def middleBit (a j : Fin 3) : ZMod 2 := if j = a ∨ j = succH a then 0 else 1

theorem passage_of_miss (φ : Fin w → Fin w) (a : Fin 3) (e : Fin 3 × Cell 3 w)
    (h : ¬ atCut a e) :
    passage e = middleBit a e.2.1 +
      middleBit a (advance (by decide : 2 ≤ 3) hw φ e.1 e.2).1 := by
  rcases e with ⟨c,j,x⟩
  by_cases v : c = 2
  · subst c
    have ne : j ≠ a := fun he => h ⟨rfl,he⟩
    exact (by decide : ∀ i k : Fin 3, k ≠ i →
      (1 : ZMod 2) = middleBit i k + middleBit i (succH k)) a j ne
  · simp only [passage,advance,ite_eq_right v]
    exact (by decide : ∀ b : ZMod 2, 0 = b + b) _

theorem passage_sum (odd : Odd w) :
    ∑ e : Fin 3 × Cell 3 w, passage e = 1 := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (2 : Fin 3)]
  · change (∑ _z : Cell 3 w, (1 : ZMod 2)) = 1
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_mul]
    obtain ⟨b,hb⟩ := odd
    rw [hb,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    rewrite [show (↑(2 : ℕ) : ZMod 2) = 0 by decide,zero_mul,zero_add,mul_one]
    decide
  · intro c _ h
    simp [passage,h]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem odd_width_duplicate {n : ℕ} (hn : 0 < n) (φ : Fin w → Fin w) (odd : Odd w)
    (v : Fin 3 → Fin n → Cell 3 w) (e : Fin 3 × Fin n ≃ Fin 3 × Cell 3 w)
    (walk : ∀ c i, (graph (by decide : 2 ≤ 3) hw φ).Uses
      (v c i) (v c (cycNext hn i)) (e (c,i)))
    (miss : Fin 3 → Fin 3) (absent : ∀ a i, ¬ atCut a (e (miss a,i))) :
    ∃ a b, a ≠ b ∧ miss a = miss b := by
  by_contra! diff
  have inj : Function.Injective miss := by
    intro a b eq
    exact Classical.byContradiction fun ne => diff a b ne eq
  have onto : Function.Surjective miss := Finite.injective_iff_surjective.mp inj
  have zero (c) : ∑ i, passage (e (c,i)) = 0 := by
    obtain ⟨a,rfl⟩ := onto c
    let f (i) := middleBit a (v (miss a) i).1
    have eq (i) : passage (e (miss a,i)) = f i + f (cycNext hn i) := by
      unfold f
      have g := passage_of_miss hw φ a _ (absent a i)
      rcases walk (miss a) i with ⟨h,l⟩ | ⟨h,l⟩
      · rw [h,l]; exact g
      · rw [h,l,add_comm]; exact g
    simp only [eq,Finset.sum_add_distrib]
    rw [show (∑ i, f (cycNext hn i)) = ∑ i, f i from Equiv.sum_comp (circle n) f]
    exact (by decide : ∀ b : ZMod 2, b + b = 0) _
  have total := (Equiv.sum_comp e passage).trans (passage_sum odd)
  rw [Fintype.sum_prod_type] at total
  simp only [zero,Finset.sum_const_zero] at total
  exact zero_ne_one total

theorem mixed_cut (φ : Fin w → Fin w) (long : 4 ≤ m ∨ m = 3 ∧ Odd w)
    (dec : HasEdgeIdKHamiltonDecomp (graph hm hw φ) 3) : ∃ i, Decorated hm hw φ i := by
  obtain ⟨hn,v,edges,bij,part,walk⟩ := dec
  let e := Equiv.ofBijective _ part
  obtain ⟨p,colour,hits,one⟩ := read_tours (graph hm hw φ) (by omega) v e bij walk
  by_contra! bad
  have missing (a : Fin m) : ∃ c : Fin 3, ∀ i, ¬ atCut a (e (c,i)) := by
    by_contra! yes
    refine bad a ⟨p,hits,one,?_⟩
    intro c
    obtain ⟨i,h⟩ := yes c
    have eq : (2,a,(e (c,i)).2.2) = e (c,i) := Prod.ext h.1.symm (Prod.ext h.2.symm rfl)
    refine ⟨(e (c,i)).2.2,?_⟩
    rw [eq,colour,Equiv.symm_apply_apply]
  choose miss absent using missing
  have dup : ∃ a b, a ≠ b ∧ miss a = miss b := by
    rcases long with h | ⟨rfl,odd⟩
    · exact four_cuts h miss
    · exact odd_width_duplicate hw (by omega : 0 < Fintype.card (Cell 3 w)) φ odd v e walk miss absent
  obtain ⟨a,b,ne,he⟩ := dup
  have h := not_two_missed hm hw φ (by omega : 0 < Fintype.card (Cell m w))
    (v (miss b)) (edges (miss b)) (bij (miss b)).2 (walk (miss b))
  have left : ∀ i, ¬ atCut a (e (miss b,i)) := by rw [← he]; exact absent a
  exact (lt_or_gt_of_ne ne).elim (fun g => h a b g left (absent b))
    (fun g => h b a g (absent b) left)

noncomputable def rotatePerm (r : ℕ) : Equiv.Perm (Fin w) := by
  have hpos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 3) hw
  have eq : rotate hpos r = (circle w)^[r] := by
    funext x
    exact Fin.ext (circle_val x r).symm
  exact Equiv.ofBijective (rotate hpos r)
    (by rw [eq]; exact bijective_of_injection _ ⟨(circle w).injective.iterate r,rfl⟩)

theorem rotate_succ (r : ℕ) (x : Fin w) :
    rotatePerm hw r (succH x) = succH (rotatePerm hw r x) := by
  apply Fin.ext
  change ((x.val + 1) % w + r) % w = ((x.val + r) % w + 1) % w
  rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]

def advancePerm (φ : Equiv.Perm (Fin w)) : Equiv.Perm (Cell m w) where
  toFun z := (succH z.1, turnEquiv φ z.1 z.2)
  invFun z := (back z.1, (turnEquiv φ (back z.1)).symm z.2)
  left_inv := by
    rintro ⟨i,h⟩
    have left : back (succH i) = i := (circle m).symm_apply_apply _
    simp only [left,Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨i,h⟩
    have right : succH (back i) = i := next_back _
    simp only [right,Equiv.apply_symm_apply]

theorem commute (r : ℕ) (z : Cell m w) (c : Fin 3) :
    let φ := rotatePerm hw r
    advancePerm φ (advance hm hw φ c z) = advance hm hw φ c (advancePerm φ z) := by
  let φ := rotatePerm hw r
  have eq (x : Cell m w) :
      advancePerm φ x = (succH x.1,turn (m := m) φ x.1.val x.2) :=
    Prod.ext rfl (turn_apply _ _ _)
  by_cases h : c = 2
  · subst c
    have e (x : Cell m w) : advance hm hw φ 2 x = advancePerm φ x := (eq x).symm
    change advancePerm φ (advance hm hw φ 2 z) = advance hm hw φ 2 (advancePerm φ z)
    rw [e,e]
  · change advancePerm φ (advance hm hw φ c z) = advance hm hw φ c (advancePerm φ z)
    unfold advance
    rw [ite_eq_right h,ite_eq_right h,eq,eq z]
    change (succH z.1,turn (m := m) φ z.1.val (succH z.2)) =
      (succH z.1,succH (turn (m := m) φ z.1.val z.2))
    unfold turn
    split
    · rfl
    · exact Prod.ext rfl (rotate_succ hw r _)

theorem move_cut (r : ℕ) (i : Fin m) (h : Decorated hm hw (rotatePerm hw r) i) :
    Decorated hm hw (rotatePerm hw r) (succH i) := by
  obtain ⟨p,hits,one,mixed⟩ := h
  let φ := rotatePerm hw r
  let f : Equiv.Perm (Cell m w) := advancePerm φ
  let g : Equiv.Perm (Fin 3 × Cell m w) := Equiv.prodCongr (Equiv.refl _) f
  let G := graph hm hw φ
  let q := p ∘ g.symm
  have entry (e) : q (g e) = p e := by unfold q; rw [Function.comp_apply,Equiv.symm_apply_apply]
  have left (e) : (G.ends (g e)).1 = f (G.ends e).1 := rfl
  have right (e) : (G.ends (g e)).2 = f (G.ends e).2 := (commute hm hw r e.2 e.1).symm
  refine ⟨q,?_,?_,?_⟩
  · intro x u
    obtain ⟨z,rfl⟩ := f.surjective x
    obtain ⟨e,h⟩ := hits z u
    refine ⟨g e,?_⟩
    change ((G.ends (g e)).1 = _ ∧ _) ∨ ((G.ends (g e)).2 = _ ∧ _)
    rw [left,right,entry]
    exact h.imp (fun a => ⟨congrArg f a.1,a.2⟩) (fun a => ⟨congrArg f a.1,a.2⟩)
  · intro c a law x y
    obtain ⟨z,rfl⟩ := f.surjective x
    obtain ⟨t,rfl⟩ := f.surjective y
    refine one c (a ∘ f) ?_ z t
    intro e he
    have l : a (G.ends (g e)).1 = a (G.ends (g e)).2 := law _ (by rw [entry]; exact he)
    rw [left,right] at l
    exact l
  · intro c
    obtain ⟨x,hx⟩ := mixed c
    refine ⟨turnEquiv φ i x,?_⟩
    change (q (g (2,i,x))).1 = c
    rw [entry]
    exact hx

theorem grow_period (r : ℕ) (long : 4 ≤ m ∨ m = 3 ∧ Odd w)
    (a : Solved m w r hm hw) (n : ℕ) :
    Solved (m + 2 * n) w r (by omega) hw := by
  obtain ⟨i,hi⟩ := mixed_cut hm hw (rotatePerm hw r) long a
  have shift (d : ℕ) : Decorated hm hw (rotatePerm hw r) ((circle m)^[d] i) := by
    induction d with
    | zero => exact hi
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact move_cut hm hw r _ ih
  obtain ⟨d,hd⟩ := circle_cyclic i ⟨m-1,by omega⟩
  have g := shift d
  rw [hd] at g
  exact seam_grow hm hw (rotatePerm hw r) g n

end Alspach8Reg.Grid
