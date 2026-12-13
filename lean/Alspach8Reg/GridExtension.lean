module

public import Alspach8Reg.GridTrace
public import Alspach8Reg.Insertion

@[expose] public section

namespace Alspach8Reg.Grid

variable {w m : ℕ} {P : ℕ → Row w} {φ : Fin w → Fin w}

def succH (h : Fin w) := cycNext (Nat.lt_of_le_of_lt (Nat.zero_le _) h.isLt) h

def circle (w : ℕ) : Equiv.Perm (Fin w) where
  toFun := succH
  invFun := back
  left_inv := by
    intro i
    change back (cycNext (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) i) = i
    apply Fin.ext
    change (if (i.val + 1) % w = 0 then w - 1 else (i.val + 1) % w - 1) = i.val
    by_cases h : i.val + 1 < w
    · rw [Nat.mod_eq_of_lt h]; split <;> omega
    · rw [show i.val + 1 = w by omega, Nat.mod_self]; split <;> omega
  right_inv := next_back

theorem circle_val (x : Fin w) (n : ℕ) : ((circle w)^[n] x).val = (x.val + n) % w := by
  induction n with
  | zero => exact (Nat.mod_eq_of_lt x.isLt).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (((circle w)^[n] x).val + 1) % w = _
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

theorem circle_cyclic : Insertion.Cyclic (circle w) := by
  intro x y
  refine ⟨w - x.val + y.val, Fin.ext ?_⟩
  rw [circle_val, ← Nat.add_assoc, Nat.add_sub_of_le x.isLt.le, Nat.add_mod_left,
    Nat.mod_eq_of_lt y.isLt]

/-- The exposed interface is indexed by the old positive tails. -/
abbrev Port (w : ℕ) := Fin w → Ink 3

structure Band (B : Port w) (U V : Row w) : Prop where
  mixed : ∀ c, ∃ h, (B h).1 = c
  first : ∀ h u, Fits U h (B h) u
  second : ∀ h u, Fits V h (U 2 h) u
  exit : ∀ h, V 2 h = B h
  middle : ∀ h, (U 2 h).1 = (B (succH h)).1
  along : ∀ h c, (B (succH h)).1 ≠ c →
    ((U 0 h).1 = c ∨ (U 1 h).1 = c) ∧ ((V 0 h).1 = c ∨ (V 1 h).1 = c)

variable {B : Port w} {U V : Row w}

def extend (m : ℕ) (P : ℕ → Row w) (U V : Row w) (j : ℕ) :=
  if j < m then P j else if j = m then U else V

theorem extend_weld (hm : 2 ≤ m) (weld : Weld m φ P) (band : Band B U V)
    (endRow : P (m - 1) 2 = B) : Weld (m + 2) φ (extend m P U V) := by
  intro j hj h u
  unfold turn
  by_cases before : j + 1 < m
  · have he := weld j (by omega) h u
    unfold turn at he
    rw [Nat.mod_eq_of_lt before, ite_eq_left before] at he
    have h' : j + 1 < m + 2 := by omega
    rw [Nat.mod_eq_of_lt h', ite_eq_left h']
    simp only [extend, ite_eq_left before, ite_eq_left (show j < m by omega)]
    exact he
  by_cases last : j + 1 = m
  · have h' : j + 1 < m + 2 := by omega
    rw [Nat.mod_eq_of_lt h', ite_eq_left h', last, show j = m - 1 by omega]
    simp [extend, show m - 1 < m by omega, endRow]
    exact band.first h u
  by_cases first : j = m
  · subst j
    rw [Nat.mod_eq_of_lt (by omega : m + 1 < m + 2), ite_eq_left (by omega : m + 1 < m + 2)]
    simpa [extend] using band.second h u
  · have e : j + 1 = m + 2 := by omega
    have he := weld (m - 1) (by omega) h u
    unfold turn at he
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self, ite_eq_right (lt_irrefl m), endRow] at he
    rw [e, Nat.mod_self, ite_eq_right (lt_irrefl _)]
    simpa [extend, show 0 < m by omega, show ¬ j < m by omega, first, band.exit] using he

theorem band_match (band : Band B U V) (c : Fin 3) (x y : Fin w → Bool)
    (hx : Horizontal U c x) (hy : Horizontal V c y)
    (cross : ∀ h, (U 2 h).1 = c → x h = y h) :
    x = y ∧ ∀ h, (B (succH h)).1 ≠ c → x h = x (succH h) := by
  have run (h) (g : (B (succH h)).1 ≠ c) :
      x h = x (succH h) ∧ y h = y (succH h) := by
    obtain ⟨a,b⟩ := band.along h c g
    exact ⟨a.elim (hx 0 (by decide) h) (hx 1 (by decide) h),
      b.elim (hy 0 (by decide) h) (hy 1 (by decide) h)⟩
  have wires : Insertion.Wires (circle w) (Equiv.refl _) (fun h => (B h).1) c x y (x,y) := by
    refine ⟨fun _ _ => ⟨rfl,rfl⟩, ?_, run⟩
    intro h g
    exact cross h ((band.middle h).trans g)
  exact ⟨Insertion.across _ _ circle_cyclic _ (band.mixed c) wires, fun h g => (run h g).1⟩

theorem extend_closed (hm : 2 ≤ m) (closed : Closed m φ P) (band : Band B U V)
    (endRow : P (m - 1) 2 = B) : Closed (m + 2) φ (extend m P U V) := by
  intro c f r
  have old (j) (hj : j < m) :
      Horizontal (P j) c (f j) ∧ ∀ h, (P j 2 h).1 = c → f j h = f (j + 1) h := by
    have l : j + 1 < m + 2 := by omega
    have a := r j (by omega)
    simp only [extend, ite_eq_left hj, Nat.mod_eq_of_lt l, turn, ite_eq_left l] at a
    exact a
  have left := r m (by omega)
  have right := r (m + 1) (by omega)
  simp [extend, turn, Nat.mod_eq_of_lt (by omega : m + 1 < m + 2)] at left
  simp [extend, turn] at right
  obtain ⟨eq, run⟩ := band_match band c (f m) (f (m+1)) left.1 right.1 left.2
  have head (h) (g : (B h).1 = c) : f (m-1) h = f m h := by
    have hf := (old (m-1) (by omega)).2 h
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m), endRow] at hf
    exact hf g
  have shorter : Runs m φ P c f := by
    intro j hj
    refine ⟨(old j hj).1, ?_⟩
    intro h g
    unfold turn
    by_cases before : j + 1 < m
    · rw [ite_eq_left before, Nat.mod_eq_of_lt before]
      exact (old j hj).2 h g
    have e : j + 1 = m := by omega
    rw [ite_eq_right before, e, Nat.mod_self]
    have right' := right.2 h
    rw [band.exit] at right'
    rw [show j = m - 1 by omega, endRow] at g
    rw [show j = m - 1 by omega, head h g, eq]
    exact right' g
  obtain ⟨v, hv⟩ := closed c f shorter
  have flat : f m = fun _ => v := by
    apply Insertion.visits_unique (circle w) circle_cyclic (fun h => (B h).1 = c)
      (band.mixed c) (f := fun _ => v)
    · exact ⟨fun h g => (head h g).symm.trans (hv (m - 1) (by omega) h), run⟩
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨v, ?_⟩
  intro j hj h
  by_cases l : j < m
  · exact hv j l h
  rcases (show j = m ∨ j = m + 1 by omega) with he | he
  · rw [he, flat]
  · rw [he, ← eq, flat]

end Alspach8Reg.Grid
