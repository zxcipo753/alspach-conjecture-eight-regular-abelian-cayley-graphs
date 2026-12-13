module

public import Alspach8Reg.ResidueBlocks

@[expose] public section

namespace Alspach8Reg.Grid.Run.Blocks

open Strip

variable {w c s r : ℕ} (B : Blocks s c) (hw : 3 ≤ w) (cw : c ≤ w)

theorem rel (z : B.Link) (b : Bool) :
    (B.point hw z b).2 = height (by omega) (if b then B.index z + 1 else B.index z) := rfl

include cw in
theorem label (z : B.Link) (b : Bool) :
    (B.point hw z b).2.val % c = if b then B.index z+1 else B.index z := by
  have := B.small z
  have h : (if b then B.index z+1 else B.index z) < c := by split <;> omega
  rw [B.rel,height_val _ (lt_of_lt_of_le h cw),Nat.mod_eq_of_lt h]

theorem joins (h : Nat.gcd w r = c) (pos : 0 < c) :
    (B.outer hw cw (rotatePerm hw r)).Spanning Finset.univ := by
  intro f fixed along
  let φ := rotatePerm hw r
  have one (x : Fin w) : f (1,x) = f (0,x) := fixed (0,x)
  have two (x : Fin w) : f (2,x) = f (1,x) := fixed (1,x)
  have same (j : Fin 3) (x : Fin w) : f (j,x) = f (0,x) := by
    fin_cases j
    · rfl
    · exact one x
    · exact (two x).trans (one x)
  let g (x : Fin w) := f (0,x)
  have step (x : Fin w) : g (φ x) = g x := by
    have h := fixed (2,x)
    change f (exterior φ 2 (Fin.last 2,x)) = f (2,x) at h
    rw [seam_step] at h
    exact h.trans (same 2 x)
  have path (x y : Fin w) (next : y.val = x.val+1) (hy : y.val < c) : g x = g y := by
    obtain ⟨i,t,ht,he⟩ := B.cover x.val (by omega)
    let z : B.Link := ⟨i,t,ht⟩
    have e : B.index z = x.val := he
    have left : height (by omega : 0 < w) (B.index z) = x := by
      rw [e]; exact Fin.ext (Nat.mod_eq_of_lt x.isLt)
    have right : height (by omega : 0 < w) (B.index z+1) = y := by
      rw [e,← next]; exact Fin.ext (Nat.mod_eq_of_lt y.isLt)
    have a : f (low z.2.val,height (by omega) (B.index z)) =
        f (low z.2.val,height (by omega) (B.index z+1)) := along z (Finset.mem_univ _)
    rw [left,right] at a
    exact (same (low z.2.val) x).symm.trans (a.trans (same (low z.2.val) y))
  have flat := residue_chain hw h pos g step path
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact (same i x).trans ((flat x y).trans (same j y).symm)

theorem tree (h : Nat.gcd w r = c) (z : B.Link) :
    (B.outer hw cw (rotatePerm hw r)).Bridge Finset.univ z := by
  let cut (x : Grid.Cell 3 w) := decide (x.2.val % c ≤ B.index z)
  refine ⟨cut,?_,?_,?_⟩
  · rintro ⟨j,x⟩
    change decide ((gate (rotatePerm hw r) j x).val % c ≤ B.index z) = _
    unfold gate
    split
    · rfl
    · rewrite [rotate_mod hw h]
      rfl
  · change decide ((B.point hw z false).2.val % c ≤ B.index z) ≠
      decide ((B.point hw z true).2.val % c ≤ B.index z)
    rw [B.label hw cw,B.label hw cw]
    simp
  · intro t _ ne
    change decide ((B.point hw t false).2.val % c ≤ B.index z) =
      decide ((B.point hw t true).2.val % c ≤ B.index z)
    rw [B.label hw cw,B.label hw cw]
    change decide (B.index t ≤ B.index z) = decide (B.index t+1 ≤ B.index z)
    have diff := B.one_index.ne ne
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

theorem connected (h : Nat.gcd w r = c) (pos : 0 < c) :
    (B.outer hw cw (rotatePerm hw r)).OneCircuit :=
  sign_test _ _ (B.outer hw cw (rotatePerm hw r)) Finset.univ (B.joins hw cw h pos) (fun z _ => B.tree hw cw h z) (.inl rfl)

end Alspach8Reg.Grid.Run.Blocks

namespace Alspach8Reg.Grid

theorem block_double {w r c : ℕ} (hw : 3 ≤ w) (h : Nat.gcd w r = c)
    (hc : 5 ≤ c) (odd : c%2 = 1) : Solved 3 w r (by decide) hw ∧
      (c < w → Decorated (by decide : 2 ≤ 3) hw (rotatePerm hw r) 0) := by
  let B := Run.splitPath hc odd
  have cw : c ≤ w := Nat.le_of_dvd (by omega) (h ▸ Nat.gcd_dvd_left w r)
  let φ := rotatePerm hw r
  let G := graph (by decide : 2 ≤ 3) hw φ
  let idx := Equiv.prodCongr (Equiv.swap (0 : Fin 3) 2) (Equiv.refl (Cell 3 w))
  let D := B.trades hw cw φ
  have size : 2 ≤ Fintype.card (Cell 3 w) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega
  have rim (x) : G.Uses x (D.outer.next x) (idx (0,x)) := by
    rcases x with ⟨j,t⟩
    fin_cases j <;> exact .inl ⟨rfl,rfl⟩
  have rib (i : Fin 2) (x) : G.Uses x ((D.inner i).next x) (idx (i.succ,x)) := by
    fin_cases i <;> exact .inl ⟨rfl,rfl⟩
  obtain ⟨p,hits,one,base,arms⟩ := D.painted G size idx rim rib (B.connected hw cw h (by omega))
    (fun i => Run.rail_one (lt_of_lt_of_le (B.bound i) cw) (B.pos i) (B.len_even i))
  refine ⟨paint_tours G p size rfl hits one,fun lt => ⟨p,hits,one,?_⟩⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    let x : Fin w := ⟨c,lt⟩
    refine ⟨x,base (0,x) ?_⟩
    intro z
    have diff (b : Bool) : (0,x) ≠ B.point hw z b := by
      intro eq
      have e := congrArg (fun t : Cell 3 w => t.2.val) eq
      change c = (B.point hw z b).2.val at e
      have := B.small z
      have le : (if b then B.index z+1 else B.index z) < w := by split <;> omega
      rw [B.rel,Run.height_val _ le] at e
      split at e <;> omega
    exact ⟨diff false,diff true⟩
  | succ i =>
    exact ⟨Run.height (by omega) (B.a i+0),arms i ⟨0,B.pos i⟩⟩

theorem long_block_double {m w r c : ℕ} (hm : 2 ≤ m) (hw : 3 ≤ w) (h : Nat.gcd w r = c)
    (hc : 5 ≤ c) (odd : c%2 = 1) (period : m%2 = 1) : Solved m w r hm hw := by
  obtain ⟨n,rfl⟩ : ∃ n, m = 3+2*n := ⟨(m-3)/2,by omega⟩
  obtain ⟨solved,mixed⟩ := block_double hw h hc odd
  by_cases lt : c < w
  · have next := move_cut (by decide : 2 ≤ 3) hw r 0 (mixed lt)
    exact seam_grow (by decide : 2 ≤ 3) hw (rotatePerm hw r)
      (move_cut (by decide : 2 ≤ 3) hw r _ next) n
  have le : c ≤ w := Nat.le_of_dvd (by omega) (h ▸ Nat.gcd_dvd_left w r)
  exact grow_period (by decide : 2 ≤ 3) hw r (.inr ⟨rfl,⟨(w-1)/2,by omega⟩⟩) solved n

theorem odd_count_double {m w r : ℕ} (hm : 2 ≤ m) (hw : 6 ≤ w)
    (odd : Nat.gcd w r % 2 = 1) (period : m%2 = 1) : Solved m w r hm (by omega) := by
  by_cases big : 5 ≤ Nat.gcd w r
  · exact long_block_double hm (by omega) rfl big odd period
  cases m with
  | zero => omega
  | succ d =>
    rcases (show Nat.gcd w r = 1 ∨ Nat.gcd w r = 3 by omega) with one | three
    · exact Strip.odd_double hw period (by omega) one
    · exact Strip.three_residue_double hw period (by omega) three

theorem odd_divisor {a n : ℕ} (odd : Odd n) (d : a ∣ n) : a % 2 = 1 := by
  obtain ⟨b,hb⟩ := odd
  obtain ⟨u,hu⟩ := d
  by_contra bad
  have eq : a = a/2+a/2 := by omega
  rw [eq,add_mul] at hu
  omega

end Alspach8Reg.Grid
