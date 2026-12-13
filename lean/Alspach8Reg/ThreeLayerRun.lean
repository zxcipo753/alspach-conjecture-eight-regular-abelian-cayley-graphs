module

public import Alspach8Reg.ThreeResidues

@[expose] public section

namespace Alspach8Reg.Grid.Run

open Strip Strands

variable {w a n : ℕ}

def low (t : ℕ) := start (side false t)
def high (t : ℕ) := stop (side false t)
def spare (t : ℕ) := other (side false t)

theorem low_high (t : ℕ) : low t ≠ high t :=
  (by decide : ∀ b, start b ≠ stop b) _

theorem unused (t : ℕ) : spare t ≠ low t ∧ spare t ≠ high t :=
  (by decide : ∀ b, other b ≠ start b ∧ other b ≠ stop b) _

theorem change_row (t : ℕ) : low (t+1) ≠ low t := by
  intro eq
  exact alternate_side false t ((by decide : ∀ x y, start x = start y → x = y) _ _ eq)

def height (hw : 0 < w) (p : ℕ) : Fin w := ⟨p%w,Nat.mod_lt _ hw⟩

theorem next_height (hw : 0 < w) (p : ℕ) :
    succH (height hw p) = height hw (p+1) := Fin.ext (Nat.mod_add_mod _ _ _)

theorem height_val (hw : 0 < w) {p : ℕ} (h : p < w) :
    (height hw p).val = p := Nat.mod_eq_of_lt h

/-- The two inner copies can use runs of unequal lengths. Each is
supported on a proper interval in the height order. -/
def rail (room : a+n < w) : Surgery (Grid.Cell 3 w) (Fin n) where
  next := Equiv.prodCongr (Equiv.refl _) (circle w)
  a t := (low t.val,height (by omega) (a+t.val))
  b t := (high t.val,height (by omega) (a+t.val))
  square _ := true
  distinct := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    have eq : height (by omega : 0 < w) (a+i.val) = height (by omega) (a+j.val) := by
      cases b <;> cases c <;> exact congrArg Prod.snd h
    have g := congrArg Fin.val eq
    rw [height_val _ (by omega : a+i.val < w),height_val _ (by omega : a+j.val < w)] at g
    have ij : i = j := by omega
    subst j
    cases b <;> cases c
    · rfl
    · exact (low_high i.val (congrArg Prod.fst h)).elim
    · exact (low_high i.val (congrArg Prod.fst h).symm).elim
    · rfl

theorem free (room : a+n < w) (j : Fin 3) (p : ℕ) (hp : p < w)
    (out : p < a ∨ a+n ≤ p) :
    (rail room).Intact (j,height (by omega) p) := by
  intro t
  have diff : height (by omega : 0 < w) p ≠ height (by omega) (a+t.val) := by
    intro eq
    have h := congrArg Fin.val eq
    rw [height_val _ hp,height_val _ (by omega : a+t.val < w)] at h
    omega
  exact ⟨fun e => diff (congrArg Prod.snd e),fun e => diff (congrArg Prod.snd e)⟩

theorem unpaired (room : a+n < w) (i : Fin n) :
    (rail room).Intact (spare i.val,height (by omega) (a+i.val)) := by
  intro j
  have same (k : Fin 3)
      (e : (spare i.val,height (by omega : 0 < w) (a+i.val)) =
        (k,height (by omega) (a+j.val))) : i = j := by
    have eq := congrArg Fin.val (Prod.mk.inj e).2
    rw [height_val _ (by omega : a+i.val < w),height_val _ (by omega : a+j.val < w)] at eq
    omega
  constructor
  · intro e
    have h := same (low j.val) e
    subst j
    exact (unused i.val).1 (congrArg Prod.fst e)
  · intro e
    have h := same (high j.val) e
    subst j
    exact (unused i.val).2 (congrArg Prod.fst e)

/-- Positions outside the run connect the exit to the entrance.
The two alternating caps then force every component label to agree. -/
theorem rail_one (room : a+n < w) (pos : 0 < n) (even : n%2 = 0) :
    (rail room).OneCircuit := by
  intro v after x y
  have hw : 0 < w := by omega
  let f (j : Fin 3) (p : ℕ) := decide (v (j,height hw p) = v y)
  let rowAt (i : ℕ) : Strands.Row := (f 0 (a+i),f 1 (a+i),f 2 (a+i))
  have same (j k : Fin 3) (p q : ℕ) (e : v (j,height hw p) = v (k,height hw q)) :
      f j p = f k q := by unfold f; rw [e]
  have go (j : Fin 3) (p : ℕ) (intact : (rail room).Intact (j,height hw p)) :
      f j p = f j (p+1) := by
    have h : v (j,succH (height hw p)) = v (j,height hw p) := after.1 _ intact
    rw [next_height] at h
    exact same j j p (p+1) h.symm
  have outside (j : Fin 3) (p : ℕ) (hp : p < w) (out : p < a ∨ a+n ≤ p) :
      f j p = f j (p+1) := go j p (free room j p hp out)
  have initialArc (j : Fin 3) (p : ℕ) (hp : p ≤ a) : f j p = f j 0 := by
    induction p with
    | zero => rfl
    | succ p ih => exact (outside j p (by omega) (.inl (by omega))).symm.trans (ih (by omega))
  have finalArc (j : Fin 3) (p : ℕ) (hp : a+n+p ≤ w) :
      f j (a+n+p) = f j (a+n) := by
    induction p with
    | zero => rfl
    | succ p ih =>
      exact (outside j (a+n+p) (by omega) (.inr (by omega))).symm.trans (ih (by omega))
  have ends (j : Fin 3) : f j (a+n) = f j a := by
    have h := finalArc j (w-(a+n)) (by omega)
    rw [show a+n+(w-(a+n)) = w by omega] at h
    have wrap : height hw w = height hw 0 := Fin.ext (by simp [height])
    have eq : f j w = f j 0 := by unfold f; rw [wrap]
    exact h.symm.trans (eq.trans (initialArc j a le_rfl).symm)
  have run (t : ℕ) (ht : t < n) :
      cap (side false t) (rowAt t) (rowAt (t+1)) := by
    have g : v (low t,height hw (a+t)) = v (high t,height hw (a+t)) ∧
        v (low t,succH (height hw (a+t))) = v (high t,succH (height hw (a+t))) :=
      after.2 ⟨t,ht⟩
    rw [next_height] at g
    have left := same _ _ _ _ g.1
    have right := same _ _ _ _ g.2
    have pass := go _ _ (unpaired room ⟨t,ht⟩)
    change f (spare t) (a+t) = f (spare t) (a+t+1) at pass
    unfold low high at left right
    unfold spare at pass
    cases h : side false t <;> rw [h] at left right pass <;> exact ⟨left,right,pass⟩
  obtain ⟨pairing,inside⟩ := Strip.reduce false rowAt n pos run
  have close : rowAt n = rowAt 0 := Prod.ext (ends 0) (Prod.ext (ends 1) (ends 2))
  rw [close,boundary,ite_eq_left even] at pairing
  have flat : rowAt 0 = Flat (f 0 a) :=
    Prod.ext rfl (Prod.ext pairing.1.symm pairing.2.2)
  have level := inside _ flat (close.trans flat)
  have uniform (j : Fin 3) (i : ℕ) (hi : i ≤ n) : f j (a+i) = f 0 a := by
    fin_cases j
    · exact congrArg Prod.fst (level i hi)
    · exact congrArg (fun t : Strands.Row => t.2.1) (level i hi)
    · exact congrArg (fun t : Strands.Row => t.2.2) (level i hi)
  have all (j : Fin 3) (p : ℕ) (hp : p < w) : f j p = f 0 a := by
    by_cases early : p ≤ a
    · exact (initialArc j p early).trans ((initialArc j a le_rfl).symm.trans (uniform j 0 (by omega)))
    by_cases late : a+n ≤ p
    · have h := finalArc j (p-(a+n)) (by omega)
      rw [Nat.add_sub_of_le late] at h
      exact h.trans (uniform j n le_rfl)
    have h := uniform j (p-a) (by omega)
    rwa [Nat.add_sub_of_le (by omega : a ≤ p)] at h
  have whole (z : Grid.Cell 3 w) : decide (v z = v y) = f 0 a := by
    rcases z with ⟨j,p⟩
    have h := all j p.val p.isLt
    unfold f at h
    rwa [show height hw p.val = p from Fin.ext (Nat.mod_eq_of_lt p.isLt)] at h
  simpa using (whole x).trans (whole y).symm

end Alspach8Reg.Grid.Run
