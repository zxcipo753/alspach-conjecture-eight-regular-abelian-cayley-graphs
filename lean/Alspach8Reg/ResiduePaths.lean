module

public import Alspach8Reg.PrimitiveRing

@[expose] public section

namespace Alspach8Reg.Grid

variable {w r c : ℕ} {X : Type}

/-- A common period follows by taking the least positive period. This version
uses equality in an arbitrary set of labels, without an additive structure. -/
theorem periodic_gcd (f : ℕ → X) (hw : 0 < w)
    (pw : ∀ i, f (i+w) = f i) (pr : ∀ i, f (i+r) = f i) :
    ∀ i, f i = f (i % Nat.gcd w r) := by
  classical
  let P (b : ℕ) := ∀ i, f (i+b) = f i
  have ex : ∃ b, 0 < b ∧ P b := ⟨w,hw,pw⟩
  let d := Nat.find ex
  have least : 0 < d ∧ P d := Nat.find_spec ex
  have many {a : ℕ} (ha : P a) (i n : ℕ) : f (i+a*n) = f i := by
    induction n with
    | zero => rw [Nat.mul_zero,Nat.add_zero]
    | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,ha,ih]
  have rem {a : ℕ} (ha : P a) (n i : ℕ) : f (i+n) = f (i+n%a) := by
    have h := many ha (i+n%a) (n/a)
    rwa [Nat.add_assoc,Nat.mod_add_div] at h
  have divides {n : ℕ} (hn : P n) : d ∣ n := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra bad
    have q : P (n%d) := fun i => (rem least.2 n i).symm.trans (hn i)
    exact (Nat.mod_lt n least.1).not_ge
      (show d ≤ n%d from Nat.find_min' ex ⟨Nat.pos_of_ne_zero bad,q⟩)
  have dg := Nat.dvd_gcd (divides pw) (divides pr)
  have full : P (Nat.gcd w r) := by
    obtain ⟨n,h⟩ := dg
    rw [h]
    exact fun i => many least.2 i n
  intro i
  simpa only [zero_add] using rem full i 0

theorem residue_fixed (hw : 3 ≤ w) (h : Nat.gcd w r = c) (f : Fin w → X)
    (fixed : ∀ x, f (rotatePerm hw r x) = f x) (x y : Fin w)
    (eq : x.val % c = y.val % c) : f x = f y := by
  let z (i : ℕ) : Fin w := ⟨i%w,Nat.mod_lt _ (by omega)⟩
  have wperiod (i : ℕ) : z (i+w) = z i := Fin.ext (Nat.add_mod_right _ _)
  have rperiod (i : ℕ) : z (i+r) = rotatePerm hw r (z i) := Fin.ext (Nat.mod_add_mod _ _ _).symm
  have agree := periodic_gcd (w := w) (r := r) (fun i => f (z i)) (by omega)
    (fun i => congrArg f (wperiod i)) (fun i => (congrArg f (rperiod i)).trans (fixed _))
  have self (i : Fin w) : z i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have a := agree x.val
  have b := agree y.val
  rw [self,h,eq] at a
  rw [self,h] at b
  exact a.trans b.symm

theorem rotate_mod (hw : 3 ≤ w) (h : Nat.gcd w r = c) (x : Fin w) :
    (rotatePerm hw r x).val % c = x.val % c := by
  have cw : c ∣ w := h ▸ Nat.gcd_dvd_left w r
  have cr : c ∣ r := h ▸ Nat.gcd_dvd_right w r
  change (x.val + r) % w % c = x.val % c
  rw [Nat.mod_mod_of_dvd _ cw,Nat.add_mod,Nat.mod_eq_zero_of_dvd cr,Nat.add_zero,Nat.mod_mod]

theorem residue_chain (hw : 3 ≤ w) (h : Nat.gcd w r = c) (pos : 0 < c)
    (f : Fin w → X) (fixed : ∀ x, f (rotatePerm hw r x) = f x)
    (join : ∀ x y : Fin w, y.val = x.val+1 → y.val < c → f x = f y) :
    ∀ x y, f x = f y := by
  have bound : c ≤ w := Nat.le_of_dvd (by omega) (h ▸ Nat.gcd_dvd_left w r)
  have base (i : ℕ) (hi : i < c) : f ⟨i, by omega⟩ = f ⟨0,by omega⟩ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (join ⟨i,by omega⟩ ⟨i+1,by omega⟩ rfl hi).symm.trans (ih (by omega))
  have atZero (x : Fin w) : f x = f ⟨0,by omega⟩ := by
    have lt := Nat.mod_lt x.val pos
    exact (residue_fixed hw h f fixed x ⟨x.val % c,by omega⟩
      (Nat.mod_eq_of_lt lt).symm).trans (base _ lt)
  exact fun x y => (atZero x).trans (atZero y).symm

/-- On each orbit all equalities except possibly a single one already
force the last one. The weight isolates the residue of that edge. -/
theorem restore_residue (hw : 3 ≤ w) (h : Nat.gcd w r = c)
    (f : Fin w → Bool) (ok : ∀ x : Fin w, c ≤ x.val → f x = f (rotatePerm hw r x)) :
    ∀ x, f (rotatePerm hw r x) = f x := by
  intro x
  by_cases big : c ≤ x.val
  · exact (ok _ big).symm
  let φ := rotatePerm hw r
  let cost (z : Fin w) : ℤ := if z.val % c = x.val ∧ f z = true then 1 else 0
  have total : (∑ z, (cost (φ z) - cost z)) = 0 := by
    rw [Finset.sum_sub_distrib,Equiv.sum_comp φ cost,sub_self]
  have other (z : Fin w) (ne : z ≠ x) : cost (φ z) - cost z = 0 := by
    unfold cost φ
    rw [rotate_mod hw h]
    by_cases hz : c ≤ z.val
    · rw [← ok z hz,sub_self]
    · have diff : z.val ≠ x.val := fun he => ne (Fin.ext he)
      simp [Nat.mod_eq_of_lt (lt_of_not_ge hz),diff]
  rw [Finset.sum_eq_single x (fun z _ => other z) (fun g => (g (Finset.mem_univ x)).elim)] at total
  unfold cost φ at total
  rw [rotate_mod hw h,Nat.mod_eq_of_lt (lt_of_not_ge big)] at total
  cases a : f (rotatePerm hw r x) <;> cases b : f x <;> first | rfl | simp [a,b] at total

end Alspach8Reg.Grid
