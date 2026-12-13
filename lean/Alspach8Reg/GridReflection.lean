module

public import Alspach8Reg.MixedCuts

@[expose] public section

namespace Alspach8Reg.Grid

variable {m w r : ℕ}

def reflect (w : ℕ) : Equiv.Perm (Fin w) where
  toFun h := ⟨w-1-h.val,by omega⟩
  invFun h := ⟨w-1-h.val,by omega⟩
  left_inv := by
    intro h
    apply Fin.ext
    change w-1-(w-1-h.val) = h.val
    omega
  right_inv := by
    intro h
    apply Fin.ext
    change w-1-(w-1-h.val) = h.val
    omega

theorem reflect_step (h : Fin w) : succH (reflect w (succH h)) = reflect w h := by
  apply Fin.ext
  change (w-1-(h.val+1)%w+1)%w = w-1-h.val
  by_cases e : h.val+1 < w
  · rw [Nat.mod_eq_of_lt e,Nat.mod_eq_of_lt (by omega : w-1-(h.val+1)+1 < w)]
    omega
  · rw [show h.val+1 = w by omega,Nat.mod_self,
      show w-1-0+1 = w by omega,Nat.mod_self]
    omega

theorem reflect_twist (hw : 3 ≤ w) (hr : r < w) (h : Fin w) :
    reflect w (rotate (by omega) r h) = rotate (by omega) (w-r) (reflect w h) := by
  apply Fin.ext
  change w-1-(h.val+r)%w = (w-1-h.val+(w-r))%w
  by_cases e : h.val+r < w
  · rw [Nat.mod_eq_of_lt e]
    rw [show w-1-h.val+(w-r) = w-1-(h.val+r)+w by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : w-1-(h.val+r) < w)]
  · have high : h.val+r = h.val+r-w+w := by omega
    rw [high,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : h.val+r-w < w),
      Nat.mod_eq_of_lt (by omega : w-1-h.val+(w-r) < w)]
    omega

/-- A reflected horizontal edge must be indexed by its old head. The
two horizontal labels remain distinct under this permutation. -/
theorem reflect_solved (hm : 2 ≤ m) (hw : 3 ≤ w) (hr : r < w) (sol : Solved m w r hm hw) :
    Solved m w (w-r) hm hw := by
  let f := Equiv.prodCongr (Equiv.refl (Fin m)) (reflect w)
  let map (c : Fin 3) := if c = 2 then reflect w else (circle w).trans (reflect w)
  let g : Equiv.Perm (Fin 3 × Cell m w) :=
    { toFun := fun z => (z.1,z.2.1,map z.1 z.2.2)
      invFun := fun z => (z.1,z.2.1,(map z.1).symm z.2.2)
      left_inv := by rintro ⟨c,i,h⟩; simp
      right_inv := by rintro ⟨c,i,h⟩; simp }
  unfold Solved at sol ⊢
  apply sol.transport f g
  rintro ⟨c,i,h⟩
  change SameUndirEdge (i,reflect w h) (f (advance hm hw (rotate (by omega) r) c (i,h)))
    (i,map c h) (advance hm hw (rotate (by omega) (w-r)) c (i,map c h))
  by_cases e : c = 2
  · subst c
    have he : map 2 = reflect w := ite_eq_left rfl
    rw [he]
    refine .inl ⟨rfl,Prod.ext rfl ?_⟩
    change reflect w (if i.val+1 < m then h else rotate (by omega) r h) =
      if i.val+1 < m then reflect w h else rotate (by omega) (w-r) (reflect w h)
    split
    · rfl
    · exact reflect_twist hw hr h
  · have he : map c h = reflect w (succH h) :=
      by unfold map; rewrite [ite_eq_right e]; rfl
    unfold advance
    rw [ite_eq_right e,ite_eq_right e,he]
    exact .inr ⟨Prod.ext rfl (reflect_step h).symm,rfl⟩

theorem two_period_table (hw : 3 ≤ w) (r : ℕ) (t : Table)
    (test : t.test (by decide : 2 ≤ 2) hw (rotate (by omega) r) = true)
    (ports : ∀ c : Fin 3, ∃ (i : Fin (2*w)) (h : Fin w),
      t.edge (by decide : 2 ≤ 2) hw c.val i.val = (2,0,h)) (n : ℕ) :
    Solved (2+2*n) w r (by omega) hw := by
  let v (c : Fin 3) (i : Fin (2*w)) := t.vertex (by decide : 2 ≤ 2) hw c.val i.val
  obtain ⟨bij,part,walk⟩ := t.rows (by decide : 2 ≤ 2) hw _ test
  let e := Equiv.ofBijective _ part
  let φ := rotatePerm hw r
  obtain ⟨p,col,hits,one⟩ := read_tours (graph (by decide : 2 ≤ 2) hw φ)
    (Nat.mul_pos (by decide : 0 < 2) (by omega : 0 < w)) v e bij walk
  have mixed : Decorated (by decide : 2 ≤ 2) hw φ 0 := by
    refine ⟨p,hits,one,?_⟩
    intro c
    obtain ⟨i,h,eq⟩ := ports c
    change e (c,i) = (2,0,h) at eq
    exact ⟨h,by rw [← eq,col,Equiv.symm_apply_apply]⟩
  exact seam_grow (by decide : 2 ≤ 2) hw φ (move_cut (by decide) hw r 0 mixed) n

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_6_2_2 (n : ℕ) : Solved (2+2*n) 6 2 (by omega) (by omega) := by
  refine two_period_table (by omega) 2 seed_6_2_2_table (by rfl) ?_ n
  intro c
  fin_cases c
  · exact ⟨⟨6,by omega⟩,⟨2,by omega⟩,rfl⟩
  · exact ⟨⟨6,by omega⟩,⟨3,by omega⟩,rfl⟩
  · exact ⟨⟨0,by omega⟩,⟨0,by omega⟩,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_8_2_2 (n : ℕ) : Solved (2+2*n) 8 2 (by omega) (by omega) := by
  refine two_period_table (by omega) 2 seed_8_2_2_table (by rfl) ?_ n
  intro c
  fin_cases c
  · exact ⟨⟨1,by omega⟩,⟨7,by omega⟩,rfl⟩
  · exact ⟨⟨2,by omega⟩,⟨2,by omega⟩,rfl⟩
  · exact ⟨⟨4,by omega⟩,⟨4,by omega⟩,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem grow_10_2_4 (n : ℕ) : Solved (2+2*n) 10 4 (by omega) (by omega) := by
  refine two_period_table (by omega) 4 seed_10_2_4_table (by rfl) ?_ n
  intro c
  fin_cases c
  · exact ⟨⟨3,by omega⟩,⟨6,by omega⟩,rfl⟩
  · exact ⟨⟨2,by omega⟩,⟨2,by omega⟩,rfl⟩
  · exact ⟨⟨0,by omega⟩,⟨0,by omega⟩,rfl⟩

end Alspach8Reg.Grid
