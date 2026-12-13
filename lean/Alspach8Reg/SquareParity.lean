module

public import Alspach8Reg.Growth

@[expose] public section

namespace Alspach8Reg.Grid

theorem four {m r : ℕ} (hm : 2 ≤ m) (hr : r < 4) (nonzero : m = 2 → r ≠ 0)
    (parity : 3 ≤ m → m % 2 = r % 2) : Solved m 4 r hm (by omega) := by
  by_cases small : m = 2
  · subst m
    have := nonzero rfl
    rcases (show r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl
    exacts [seed_4_2_1, seed_4_2_2, seed_4_2_3]
  have hp := parity (by omega)
  by_cases odd : m % 2 = 1
  · obtain ⟨n, hn⟩ : ∃ n, m = 3 + 2 * n := ⟨(m - 3) / 2, by omega⟩
    subst m
    rcases (show r = 1 ∨ r = 3 by omega) with rfl | rfl
    · exact grow_4_3_1 n
    · exact grow_4_3_3 n
  · obtain ⟨n, hn⟩ : ∃ n, m = 4 + 2 * n := ⟨(m - 4) / 2, by omega⟩
    subst m
    rcases (show r = 0 ∨ r = 2 by omega) with rfl | rfl
    · exact grow_4_4_0 n
    · exact grow_4_4_2 n

theorem five {m r : ℕ} (hm : 2 ≤ m) (hr : r < 5) (nonzero : m = 2 → r ≠ 0) :
    Solved m 5 r hm (by omega) := by
  by_cases small : m = 2
  · subst m
    have := nonzero rfl
    rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl
    exacts [seed_5_2_1, seed_5_2_2, seed_5_2_3, seed_5_2_4]
  by_cases odd : m % 2 = 1
  · obtain ⟨n, hn⟩ : ∃ n, m = 3 + 2 * n := ⟨(m - 3) / 2, by omega⟩
    subst m
    interval_cases r
    exacts [grow_5_3_0 n, grow_5_3_1 n, grow_5_3_2 n, grow_5_3_3 n, grow_5_3_4 n]
  · obtain ⟨n, hn⟩ : ∃ n, m = 4 + 2 * n := ⟨(m - 4) / 2, by omega⟩
    subst m
    interval_cases r
    exacts [grow_5_4_0 n, grow_5_4_1 n, grow_5_4_2 n, grow_5_4_3 n, grow_5_4_4 n]

theorem up_to_five {m w r : ℕ} (hm : 2 ≤ m) (hw : 4 ≤ w) (small : w ≤ 5) (hr : r < w)
    (nonzero : m = 2 → r ≠ 0) (parity : w = 4 → 3 ≤ m → m % 2 = r % 2) :
    Solved m w r hm (by omega) := by
  rcases (show w = 4 ∨ w = 5 by omega) with rfl | rfl
  · exact four hm hr nonzero (parity rfl)
  · exact five hm hr nonzero

/-- A layer of a tour which uses neither boundary cut is isolated. A cut at
width four with all counts even has at least one absent colour. -/
theorem missing_colour (a b c : ℕ) (size : a + b + c = 4)
    (ha : Even a) (hb : Even b) (hc : Even c) : a = 0 ∨ b = 0 ∨ c = 0 := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨w, hw⟩ := hc
  omega

theorem four_cuts {m : ℕ} (hm : 4 ≤ m) (miss : Fin m → Fin 3) :
    ∃ i j, i ≠ j ∧ miss i = miss j := by
  by_contra! h
  have hi : Function.Injective miss := by
    intro i j he
    exact Classical.byContradiction fun g => h i j g he
  have := Fintype.card_le_of_injective miss hi
  rw [Fintype.card_fin, Fintype.card_fin] at this
  omega

end Alspach8Reg.Grid

namespace Alspach8Reg.Grid

variable {m n : ℕ}

/-- On an even cycle a binary label cannot change on every edge but one. -/
theorem not_one_defect (hn : 0 < n) (even : Even n) (x : Fin n → ℕ) (a : Fin n)
    (fixed : x (cycNext hn a) = x a)
    (flip : ∀ i, i ≠ a → x i + x (cycNext hn i) = 1) : False := by
  have eq : ∑ i, x (cycNext hn i) = ∑ i, x i :=
    Equiv.sum_comp (circle n) x
  have erase : ∑ i ∈ Finset.univ.erase a, (x i + x (cycNext hn i)) = n - 1 := by
    calc
      _ = ∑ _i ∈ Finset.univ.erase a, (1 : ℕ) :=
        Finset.sum_congr rfl fun i hi => flip i (Finset.mem_erase.mp hi).1
      _ = n - 1 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
  have total := Finset.add_sum_erase Finset.univ
    (fun i => x i + x (cycNext hn i)) (Finset.mem_univ a)
  rw [erase, fixed, Finset.sum_add_distrib, eq] at total
  obtain ⟨d, hd⟩ := even
  omega

def atCut {w : ℕ} (a : Fin m) (e : Fin 3 × Cell m w) : Prop := e.1 = 2 ∧ e.2.1 = a

/-- Toggling the columns strictly after a chosen cut moves the defect at the
seam to that cut. -/
def bit (a : Fin m) (z : Cell m 4) :=
  (z.1.val + z.2.val + if a < z.1 then 1 else 0) % 2

theorem bit_step (hm : 2 ≤ m) {r : ℕ} (bad : m % 2 ≠ r % 2)
    (a : Fin m) (e : Fin 3 × Cell m 4) :
    let z := advance hm (by decide : 3 ≤ 4) (rotate (by decide) r) e.1 e.2
    (atCut a e → bit a z = bit a e.2) ∧
      (¬ atCut a e → bit a e.2 + bit a z = 1) := by
  rcases e with ⟨c, j, h⟩
  by_cases he : c = 2
  · subst c
    by_cases hj : j.val + 1 < m
    · simp only [atCut, advance, ↓reduceIte, true_and, ite_eq_left hj, bit, cycNext,
        Nat.mod_eq_of_lt hj]
      split_ifs <;> constructor <;> intro h' <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
    · have eq : j.val + 1 = m := by omega
      simp only [atCut, advance, ↓reduceIte, true_and, bit, cycNext, eq, Nat.mod_self,
        rotate]
      split_ifs <;> constructor <;> intro h' <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
  · simp only [atCut, advance, he, ↓reduceIte, false_and, not_false_eq_true,
      false_implies, true_implies, true_and, bit, cycNext]
    split_ifs <;> omega

theorem missing_or_unique (f : Fin 4 → Fin 3) :
    (∃ c, ∀ i, f i ≠ c) ∨ (∃ i, ∀ j, f j = f i → j = i) := by
  have h : ∀ a b c d : Fin 3, (∃ x, ∀ i : Fin 4, ![a,b,c,d] i ≠ x) ∨
      (∃ i : Fin 4, ∀ j : Fin 4, ![a,b,c,d] j = ![a,b,c,d] i → j = i) := by
    decide
  have he : f = ![f 0, f 1, f 2, f 3] := by funext i; fin_cases i <;> rfl
  rw [he]
  exact h _ _ _ _

theorem not_singleton_cut (hm : 2 ≤ m) {r : ℕ} (bad : m % 2 ≠ r % 2) (a : Fin m)
    (hn : 0 < n) (even : Even n) (v : Fin 3 → Fin n → Cell m 4)
    (e : Fin 3 × Fin n ≃ Fin 3 × Cell m 4)
    (walk : ∀ c i, (graph hm (by decide : 3 ≤ 4) (rotate (by decide) r)).Uses
      (v c i) (v c (cycNext hn i)) (e (c,i))) :
    ∀ h : Fin 4, ¬ ∀ z, (e.symm (2,a,z)).1 = (e.symm (2,a,h)).1 → z = h := by
  intro h hh
  have back (c i) (cut : atCut a (e (c,i))) :
      e.symm (2,a,(e (c,i)).2.2) = (c,i) := by
    have eq : (2,a,(e (c,i)).2.2) = e (c,i) := Prod.ext cut.1.symm (Prod.ext cut.2.symm rfl)
    rw [eq, Equiv.symm_apply_apply]
  let c := (e.symm (2,a,h)).1
  let i := (e.symm (2,a,h)).2
  have ei : e (c,i) = (2,a,h) := e.apply_symm_apply _
  have uniqueSlot (j) (cut : atCut a (e (c,j))) : j = i := by
    have eq := back c j cut
    have g := hh (e (c,j)).2.2 (by rw [eq])
    rw [g] at eq
    exact (congrArg Prod.snd eq).symm
  have labels (j) :
      (atCut a (e (c,j)) → bit a (v c (cycNext hn j)) = bit a (v c j)) ∧
      (¬ atCut a (e (c,j)) → bit a (v c j) + bit a (v c (cycNext hn j)) = 1) := by
    have g := bit_step hm bad a (e (c,j))
    rcases walk c j with ⟨x,y⟩ | ⟨x,y⟩
    · rw [x,y]; exact g
    · rw [x,y, Nat.add_comm]
      exact ⟨fun he => (g.1 he).symm, g.2⟩
  have atI : atCut a (e (c,i)) := by rw [ei]; exact ⟨rfl, rfl⟩
  exact (not_one_defect hn even (fun j => bit a (v c j)) i ((labels i).1 atI)
    (fun j ne => (labels j).2 (fun he => ne (uniqueSlot j he)))).elim

theorem missed (hm : 2 ≤ m) {r : ℕ} (bad : m % 2 ≠ r % 2) (a : Fin m)
    (hn : 0 < n) (even : Even n) (v : Fin 3 → Fin n → Cell m 4)
    (e : Fin 3 × Fin n ≃ Fin 3 × Cell m 4)
    (walk : ∀ c i, (graph hm (by decide : 3 ≤ 4) (rotate (by decide) r)).Uses
      (v c i) (v c (cycNext hn i)) (e (c,i))) :
    ∃ c, ∀ i, ¬ atCut a (e (c,i)) := by
  let col (h : Fin 4) := (e.symm (2,a,h)).1
  have back (c i) (cut : atCut a (e (c,i))) :
      e.symm (2,a,(e (c,i)).2.2) = (c,i) := by
    have eq : (2,a,(e (c,i)).2.2) = e (c,i) := Prod.ext cut.1.symm (Prod.ext cut.2.symm rfl)
    rw [eq, Equiv.symm_apply_apply]
  rcases missing_or_unique col with ⟨c, hc⟩ | ⟨h, hh⟩
  · exact ⟨c, fun i hi => hc _ (congrArg Prod.fst (back c i hi))⟩
  · exact (not_singleton_cut hm bad a hn even v e walk h hh).elim

end Alspach8Reg.Grid
