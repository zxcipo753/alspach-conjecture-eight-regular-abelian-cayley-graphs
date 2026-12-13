module

public import Alspach8Reg.PrimeSplit
public import Alspach8Reg.Bounds

@[expose] public section

namespace Alspach8Reg

def Rough (n k : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ n → 9 * (k - 2) + 1 ≤ p

theorem Rough.inherit {n m k b : ℕ} (h : Rough n k) (hd : m ∣ n) (hb : b ≤ k) :
    Rough m b := by
  intro p hp hm
  have := h p hp (dvd_trans hm hd)
  omega

theorem Rough.odd {n k : ℕ} (h : Rough n k) (hk : 4 ≤ k) : Odd n := by
  rcases Nat.even_or_odd n with hn | hn
  · have := h 2 Nat.prime_two (even_iff_two_dvd.mp hn)
    omega
  · exact hn

theorem Rough.lower {n k : ℕ} (h : Rough n k) (hn : 1 < n) : 9 * (k - 2) + 1 ≤ n := by
  have prime := Nat.minFac_prime (show n ≠ 1 from ne_of_gt hn)
  exact (h _ prime (Nat.minFac_dvd _)).trans (Nat.le_of_dvd (by omega) (Nat.minFac_dvd _))

theorem Rough.square {n k : ℕ} (h : Rough n k) (hc : Composite n) :
    (9 * (k - 2) + 1) ^ 2 ≤ n := by
  have h1 := hc.1
  have prime := Nat.minFac_prime (ne_of_gt h1)
  have lb := h _ prime (Nat.minFac_dvd n)
  obtain ⟨q, eq⟩ := Nat.minFac_dvd n
  have one : 1 < q := by
    by_contra! hq
    rcases (show q = 0 ∨ q = 1 by omega) with hq | hq
    · rw [hq, mul_zero] at eq
      omega
    · rw [hq, mul_one] at eq
      exact hc.2 (eq.symm ▸ prime)
  have hd : q ∣ n := ⟨n.minFac, eq.trans (Nat.mul_comm _ _)⟩
  have bound := (h.inherit hd (le_refl k)).lower one
  rw [sq]
  exact (Nat.mul_le_mul lb bound).trans_eq eq.symm

variable {A Q : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Q] [Fintype Q] {k : ℕ}

theorem Rough.width {x : A} (h : Rough (Fintype.card A) k) (ho : x + x ≠ 0) :
    9 * (k - 2) + 1 ≤ addOrderOf x :=
  (h.inherit (addOrderOf_dvd_card (x := x)) (le_refl k)).lower (by have := ordinary_order ho; omega)

theorem Rough.index (h : Rough (Fintype.card A) k) (x : A) : Rough (dirIndex x) k :=
  h.inherit ⟨addOrderOf x, (size_index x).symm.trans (Nat.mul_comm _ _)⟩ (le_refl _)

theorem Rough.ordinary (h : Rough (Fintype.card A) k) (hk : 4 ≤ k) {x : A} (hx : x ≠ 0) :
    x + x ≠ 0 := by
  intro he
  have d : addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [two_nsmul, he])
  rcases (Nat.dvd_prime Nat.prime_two).mp d with g | g
  · have e := addOrderOf_nsmul_eq_zero x
    rw [g, one_smul] at e
    exact hx e
  · have := (h.inherit (addOrderOf_dvd_card (x := x)) (le_refl k)).lower (by omega)
    omega

structure Exterior (L : LabelledOrdinaryCayley A k) (i : Fin k)
    (π : Projection (L.dirs i) Q) (b : ℕ) where
  label : Fin b → Fin k
  injective : Function.Injective label
  projected : LabelledOrdinaryCayley Q b
  value : ∀ j, projected.dirs j = π.map (L.dirs (label j))
  covers : ∀ j, π.map (L.dirs j) ≠ 0 → ∃ a, label a = j

theorem make_exterior (L : LabelledOrdinaryCayley A k) (i : Fin k)
    (π : Projection (L.dirs i) Q) (hi : 1 < dirIndex (L.dirs i))
    (hk : 4 ≤ k) (h : Rough (Fintype.card Q) k) :
    ∃ b : ℕ, 0 < b ∧ b < k ∧ Nonempty (Exterior L i π b) := by
  classical
  let T := Finset.univ.filter (fun j => π.map (L.dirs j) ≠ 0)
  have non : T.Nonempty := by
    obtain ⟨j, hj⟩ := outside_exists L i (fun g => (ne_of_gt hi) ((index_one _).mpr g))
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => hj ((π.zero _).mp he)⟩⟩
  have sub : T ⊆ Finset.univ.erase i := by
    intro j hj
    have hne := (Finset.mem_filter.mp hj).2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    exact hne ((π.zero _).mpr (InCycle.refl _))
  have size : T.card < k := by
    have le := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at le
    omega
  let e := (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥T = T.card)).symm
  let f (a : Fin T.card) : Fin k := (e a).val
  have hits (j) (hj : π.map (L.dirs j) ≠ 0) : ∃ a, f a = j := by
    obtain ⟨a, ha⟩ := e.surjective ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  let P : LabelledOrdinaryCayley Q T.card :=
    { dirs := fun a => π.map (L.dirs (f a))
      dirs_not_two_torsion := fun a => h.ordinary hk (Finset.mem_filter.mp (e a).property).2
      connected := π.connected L f hits }
  exact ⟨T.card, Finset.card_pos.mpr non, size,
    ⟨f, fun _ _ he => e.injective (Subtype.ext he), P, fun _ => rfl, hits⟩⟩

end Alspach8Reg
