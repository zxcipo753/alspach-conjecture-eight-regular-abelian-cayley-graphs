module

public import Alspach8Reg.PrimitiveRing
public import Alspach8Reg.TourOrders

@[expose] public section

namespace Alspach8Reg

open Grid

theorem Strip.exterior_cyclic {X : Type} (φ : Equiv.Perm X) (one : SingleOrbit φ) (d : ℕ) :
    SingleOrbit (Strip.exterior φ d) := by
  intro f hf
  have flat (i : Fin (d+1)) (x : X) : f (i,x) = f (0,x) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have g := hf (i.castSucc,x)
      rw [Strip.open_step] at g
      exact g.trans ih
  have jump (x : X) : f (0,φ x) = f (0,x) := by
    have g := hf (Fin.last d,x)
    rw [Strip.seam_step] at g
    exact g.trans (flat _ _)
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact (flat i x).trans ((one (fun z => f (0,z)) jump x y).trans (flat j y).symm)

namespace RotationBundle

variable {k N w : ℕ} (B : RotationBundle k w N) (c : Fin (k-1))

def offset (n : ℕ) := ∑ i : Fin N, if i.val < n then (B.shift c i).val else 0

def voltage := ∑ i : Fin N, (B.shift c i).val

theorem offset_zero : B.offset c 0 = 0 := by simp [offset]

theorem offset_full : B.offset c N = B.voltage c := by
  unfold offset voltage
  exact Finset.sum_congr rfl (fun i _ => ite_eq_left i.isLt)

theorem offset_step (j : Fin N) :
    B.offset c (j.val+1) = B.offset c j.val + (B.shift c j).val := by
  have term (i : Fin N) :
      (if i.val < j.val+1 then (B.shift c i).val else 0) =
      (if i.val < j.val then (B.shift c i).val else 0) +
      (if j = i then (B.shift c j).val else 0) := by
    by_cases h : j = i
    · subst i; simp
    · split_ifs <;> omega
  unfold offset
  simp_rw [term]
  rw [Finset.sum_add_distrib]
  simp

noncomputable def slide (i : Fin N) := rotatePerm B.width (B.offset c i.val)

noncomputable def frame : Equiv.Perm (Cell N w) where
  toFun z := (B.order c z.1,B.slide c z.1 z.2)
  invFun z := ((B.order c).symm z.1,(B.slide c ((B.order c).symm z.1)).symm z.2)
  left_inv := by rintro ⟨i,x⟩; simp
  right_inv := by rintro ⟨i,x⟩; simp

noncomputable def move (z : Cell N w) : Cell N w :=
  let i := (B.order c).symm z.1
  (B.order c (succH i),rotatePerm B.width (B.shift c i).val z.2)

theorem move_at (i : Fin N) (x : Fin w) : B.move c (B.order c i,x) =
    (B.order c (succH i),rotatePerm B.width (B.shift c i).val x) := by
  simp [move]

theorem move_ne (z : Cell N w) : B.move c z ≠ z := by
  rcases z with ⟨j,x⟩
  obtain ⟨i,rfl⟩ := (B.order c).surjective j
  rw [move_at]
  intro h
  exact cycNext_ne (le_trans (by decide : 2 ≤ 3) B.columns) i
    ((B.order c).injective (congrArg Prod.fst h.symm))

theorem vertical_frame (i : Fin N) (x : Fin w) :
    B.frame c (i,succH x) = ((B.frame c (i,x)).1,succH (B.frame c (i,x)).2) :=
  Prod.ext rfl (rotate_succ B.width (B.offset c i.val) x)

variable {d : ℕ}

theorem straight (B : RotationBundle k w (d+1)) (c : Fin (k-1)) (z : Cell (d+1) w) :
    B.frame c (Strip.exterior (rotatePerm B.width (B.voltage c)) d z) = B.move c (B.frame c z) := by
  rcases z with ⟨i,x⟩
  change B.frame c _ = B.move c (B.order c i,B.slide c i x)
  rw [move_at]
  refine Prod.ext rfl ?_
  change B.slide c (succH i) (Strip.gate (rotatePerm B.width (B.voltage c)) i x) =
    rotatePerm B.width (B.shift c i).val (B.slide c i x)
  by_cases h : i.val < d
  · rw [Strip.gate,ite_eq_left h]
    apply Fin.ext
    change (x.val + B.offset c (succH i).val)%w =
      ((x.val + B.offset c i.val)%w + (B.shift c i).val)%w
    have hi : (succH i).val = i.val+1 := Nat.mod_eq_of_lt (by omega)
    rw [hi,offset_step,Nat.mod_add_mod,Nat.add_assoc]
  · rw [Strip.gate,ite_eq_right h]
    have last : i.val+1 = d+1 := by omega
    have hi : (succH i).val = 0 := by
      change (i.val+1)%(d+1) = 0
      rw [last,Nat.mod_self]
    apply Fin.ext
    change ((x.val + B.voltage c)%w + B.offset c (succH i).val)%w =
      ((x.val + B.offset c i.val)%w + (B.shift c i).val)%w
    rw [hi,offset_zero,Nat.add_zero,Nat.mod_mod,Nat.mod_add_mod,Nat.add_assoc,
      ← offset_step,last,offset_full]

theorem one_move (B : RotationBundle k w (d+1)) (c : Fin (k-1)) (unit : B.count c = 1) :
    ∀ f : Cell (d+1) w → ℤ, (∀ v, f (B.move c v) = f v) → ∀ x y, f x = f y := by
  intro f hf x y
  let φ := rotatePerm B.width (B.voltage c)
  have one : SingleOrbit φ := Strip.rotation_one _ unit
  obtain ⟨a,rfl⟩ := (B.frame c).surjective x
  obtain ⟨b,rfl⟩ := (B.frame c).surjective y
  exact Strip.exterior_cyclic φ one d (fun z => f (B.frame c z))
    (fun z => by rw [straight,hf]) a b

end RotationBundle

end Alspach8Reg
