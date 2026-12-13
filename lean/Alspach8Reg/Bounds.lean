module

public import Alspach8Reg.RotationPools

@[expose] public section

namespace Alspach8Reg

def ceilDiv (a b : ℕ) := (a + b - 1) / b

theorem ceilDiv_le {a b c : ℕ} (hb : 0 < b) (h : a ≤ c * b) : ceilDiv a b ≤ c := by
  unfold ceilDiv
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
  omega

theorem le_ceilDiv_mul {a b : ℕ} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have h := Nat.mod_add_div (a + b - 1) b
  have l := Nat.mod_lt (a + b - 1) hb
  unfold ceilDiv
  rw [Nat.mul_comm]
  omega

def pieceLength (w : ℕ) := 2 * ((w - 4) / 6)

def pieces (w : ℕ) := ceilDiv (w - 1) (pieceLength w)

theorem phase_room (w : ℕ) (hw : 4 ≤ w) : 3 * (pieceLength w + 1) < w := by
  unfold pieceLength
  omega

theorem piece_count {w : ℕ} (hw : 11 ≤ w) (odd : Odd w) (h : w ≠ 15) : pieces w ≤ 6 := by
  obtain ⟨a, ha⟩ := odd
  unfold pieces pieceLength
  apply ceilDiv_le <;> omega

theorem pool_budget {w N d : ℕ} (hd : 1 ≤ d) (hw : 11 ≤ w) (odd : Odd w)
    (base : 60 * d ≤ N) (safe : w ≠ 15 ∨ d ≤ 10) :
    4 + 3 * pieces w * (d - 1) + pieces w ≤ N / 3 := by
  by_cases h : w = 15
  · subst w
    have hp : pieces 15 = 7 := rfl
    rw [hp]
    omega
  · have hp := piece_count hw odd h
    have h' := Nat.mul_le_mul_right (d - 1) (Nat.mul_le_mul_left 3 hp)
    omega

theorem even_pool_budget {w N d : ℕ} (hw : 10 ≤ w) (hd : 1 ≤ d)
    (base : 60 * d ≤ N) :
    ceilDiv (w / 2 - 1) (pieceLength w) ≤ 3 ∧ 4 + 9 * (d - 1) + 3 ≤ N / 3 := by
  constructor
  · unfold pieceLength
    apply ceilDiv_le <;> omega
  · omega

theorem even_pieces {w : ℕ} (hw : 10 ≤ w) (even : Even w) :
    ceilDiv (w - 2) (2 * (w / 8)) ≤ 6 := by
  obtain ⟨n, hn⟩ := even
  apply ceilDiv_le <;> omega

theorem power_pieces {w : ℕ} (hw : 10 ≤ w) (pow : ∃ e : ℕ, w = 2 ^ e) :
    ceilDiv (w - 2) (2 * (w / 8)) ≤ 4 := by
  obtain ⟨e, rfl⟩ := pow
  have h : 3 ≤ e := by
    by_contra! h
    interval_cases e <;> norm_num at hw
  have hm : 8 ∣ 2 ^ e := pow_dvd_pow 2 h
  apply ceilDiv_le <;> omega

theorem small_sweep {w N d : ℕ} (hd : 1 ≤ d) (big : 60 * d ≤ N)
    (cases : w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 9 ∨ w = 15 ∧ 10 < d) :
    2 * (w + 1 + (if w = 3 then 6 else 2) * ((w - 1) * d - 1)) < N := by
  rcases cases with rfl | rfl | rfl | rfl | ⟨rfl, _⟩ <;> norm_num <;> omega

theorem composite_pool {w N d k : ℕ} (hk : 4 ≤ k) (hd : 1 ≤ d) (hdk : d ≤ k - 2)
    (width : 9 * (k - 2) + 1 ≤ w) (odd : Odd w)
    (base : (9 * (k - 2) + 1) ^ 2 ≤ N) :
    3 + 3 * pieces w * (d - 1) + pieces w ≤ N / 3 := by
  have hp := piece_count (w := w) (by omega) odd (by omega)
  have := Nat.mul_le_mul_right (d - 1) (Nat.mul_le_mul_left 3 hp)
  have bound : 60 * d ≤ N := by
    have h : 19 ≤ 9 * (k - 2) + 1 := by omega
    have hh := Nat.mul_le_mul_left (9 * (k - 2) + 1) h
    rw [sq] at base
    omega
  omega

def blockMax (w N : ℕ) := 2 * ceilDiv (w - 1) (N - 1)

/-- Forbidden starts in a block, including the two starts touching the
previously damaged edge. Subtraction is natural subtraction. -/
theorem zero_seam_bounds {d w N : ℕ} (hd : 1 ≤ d) (hn : 19 ≤ N)
    (hN : 9 * d + 1 ≤ N) (hw : 9 * d + 1 ≤ w) :
    9 * d + 3 * blockMax w N - 13 < w ∧ 9 * d + blockMax w N - 4 < w ∧
    9 * (d - 1) + 2 < w ∧ 5 + 9 * (d - 1) + 2 < w ∧
    (w < N → blockMax w N = 2) := by
  have pos : 0 < N - 1 := by omega
  have cover := le_ceilDiv_mul (a := w - 1) pos
  have nz : 1 ≤ ceilDiv (w - 1) (N - 1) := by
    by_contra! h
    rw [show ceilDiv (w - 1) (N - 1) = 0 by omega, zero_mul] at cover
    omega
  unfold blockMax
  by_cases h : w - 1 ≤ 2 * (N - 1)
  · have := ceilDiv_le pos h
    have alt (hw' : w < N) : ceilDiv (w - 1) (N - 1) ≤ 1 :=
      ceilDiv_le pos (by omega)
    exact ⟨by omega, by omega, by omega, by omega, fun h => by have := alt h; omega⟩
  · let q := ceilDiv (w - 1) (N - 1)
    have up : q * (N - 1) ≤ w - 1 + (N - 1) - 1 := by
      unfold q ceilDiv
      exact Nat.div_mul_le_self _ _
    have le := Nat.mul_le_mul_left (q - 1) (by omega : 18 ≤ N - 1)
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul] at le
    change 1 ≤ q at nz
    have hq1 : N - 1 ≤ q * (N - 1) := Nat.le_mul_of_pos_left _ nz
    change 9 * d + 3 * (2 * q) - 13 < w ∧ 9 * d + 2 * q - 4 < w ∧ _
    omega

theorem intermediate_stack {k w t s : ℕ} (hk : 4 ≤ k) (hs : s ≤ k - 1)
    (lower : (9 * (k - 2) + 1) ^ 2 ≤ w) (upper : t * (9 * (k - 2) + 1) ≤ w) :
    3 * (t + 3 * (s - 2)) < w := by
  have h : 19 ≤ 9 * (k - 2) + 1 := by omega
  have := Nat.mul_le_mul_left t h
  have := Nat.mul_le_mul_left (9 * (k - 2) + 1) h
  rw [sq] at lower
  omega

theorem stong_threshold {k s w : ℕ} (hk : 4 ≤ k) (hs : s ≤ k - 1)
    (hw : 9 * (k - 2) + 1 ≤ w) : 6 * s - 3 ≤ w := by omega

end Alspach8Reg
