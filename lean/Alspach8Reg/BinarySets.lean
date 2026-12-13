module

public import Alspach8Reg.Cube

@[expose] public section

namespace Alspach8Reg.Binary

variable {A : Type} [AddCommGroup A] [DecidableEq A]

def In (s : Finset A) (H : AddSubgroup A) : Prop := ∀ x ∈ s, x ∈ H

def Spans (s : Finset A) : Prop := ∀ H : AddSubgroup A, In s H → ∀ x, x ∈ H

def Proper (H : AddSubgroup A) : Prop := ∃ x, x ∉ H

def Removable (s : Finset A) (x : A) : Prop :=
  ∀ H : AddSubgroup A, In (s.erase x) H → x ∈ H

omit [DecidableEq A] in
theorem obstruction {s : Finset A} (h : ¬ Spans s) :
    ∃ H : AddSubgroup A, In s H ∧ Proper H := by
  unfold Spans at h
  push Not at h
  exact h

theorem translate_size (s : Finset A) (x : A) :
    (s.image (fun y => x + y)).card = s.card :=
  Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)

theorem two_cosets (s : Finset A) {H : AddSubgroup A} (hs : In s H) {x : A} (hx : x ∉ H) :
    (s ∪ s.image (fun y => x + y)).card = 2 * s.card := by
  have hd : Disjoint s (s.image (fun y => x + y)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hb
    exact hx (by simpa using H.sub_mem (hs _ ha) (hs b hb'))
  rw [Finset.card_union_of_disjoint hd, translate_size, two_mul]

theorem five {H K : AddSubgroup A} {x y u v : A}
    (h : x ≠ 0 ∧ y ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0)
    (d : x ≠ y ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ u ≠ v)
    (a : x ∈ H ∧ y ∈ H ∧ u ∈ H ∧ v ∈ H)
    (b : x ∈ K ∧ y ∈ K ∧ u ∈ K ∧ v ∈ K) :
    ∃ s : Finset A, s.card = 5 ∧ In s H ∧ In s K := by
  obtain ⟨hx, hy, hu, hv⟩ := h
  obtain ⟨hxy, hxu, hxv, hyu, hyv, huv⟩ := d
  refine ⟨{x, y, u, v, 0}, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp_all
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    exacts [a.1, a.2.1, a.2.2.1, a.2.2.2, H.zero_mem]
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    exacts [b.1, b.2.1, b.2.2.1, b.2.2.2, K.zero_mem]

omit [AddCommGroup A] in
theorem pair_in {s : Finset A} (hs : 2 ≤ s.card) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have he : 0 < (s.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp he
  exact ⟨x, hx, y, (Finset.mem_erase.mp hy).2, (Finset.mem_erase.mp hy).1.symm⟩

variable [Fintype A]

theorem at_most_eight (n : Fintype.card A = 16) {s : Finset A} {H : AddSubgroup A}
    (hs : In s H) (hp : Proper H) : s.card ≤ 8 := by
  obtain ⟨x, hx⟩ := hp
  have h := Finset.card_le_univ (s ∪ s.image (fun y => x + y))
  rw [two_cosets s hs hx, n] at h
  omega

/-- Two different proper subgroups cannot share five elements in order 16. -/
theorem shared (n : Fintype.card A = 16) {H K : AddSubgroup A} (hp : Proper H)
    (h : ∃ s : Finset A, s.card = 5 ∧ In s H ∧ In s K) {x : A} (hx : x ∈ H) : x ∈ K := by
  by_contra hn
  obtain ⟨s, hc, h₁, h₂⟩ := h
  have hi : In (s ∪ s.image (fun y => x + y)) H := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact h₁ _ h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact H.add_mem hx (h₁ _ hy)
  have hle := at_most_eight n hi hp
  rw [two_cosets s h₂ hn, hc] at hle
  omega

theorem dependent_triple (n : Fintype.card A = 16) {s : Finset A} {H : AddSubgroup A}
    (hp : Proper H) (hi : In s H) (nz : 0 ∉ s) (inv : ∀ x ∈ s, x + x = 0)
    {a b x y : A} (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a) (hxb : x ≠ b) (hyb : y ≠ b)
    (hab : a ≠ b) (bad : ¬ Removable s a) : x + y = b := by
  unfold Removable at bad
  push Not at bad
  obtain ⟨K, hk, hn⟩ := bad
  have mx := hk x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
  have my := hk y (Finset.mem_erase.mpr ⟨hya, hy⟩)
  have mb := hk b (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
  have xn : x ≠ 0 := fun h => nz (h ▸ hx)
  have yn : y ≠ 0 := fun h => nz (h ▸ hy)
  have bn : b ≠ 0 := fun h => nz (h ▸ hb)
  by_contra he
  have d : x + y ≠ 0 := fun h => hxy (add_right_cancel (h.trans (inv y hy).symm))
  have u : x ≠ x + y := fun h => yn (add_left_cancel (h.symm.trans (add_zero _).symm))
  have v : y ≠ x + y := fun h => xn (add_right_cancel (h.symm.trans (zero_add _).symm))
  exact hn (shared n hp (five ⟨xn, yn, bn, d⟩ ⟨hxy, hxb, u, hyb, v, Ne.symm he⟩
    ⟨hi x hx, hi y hy, hi b hb, H.add_mem (hi x hx) (hi y hy)⟩
    ⟨mx, my, mb, K.add_mem mx my⟩) (hi a ha))

theorem movable_pair (n : Fintype.card A = 16) {s : Finset A} {H : AddSubgroup A}
    (hp : Proper H) (hi : In s H) (nz : 0 ∉ s) (inv : ∀ x ∈ s, x + x = 0)
    (hs : s.card = 4) : ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ Removable s a ∧ Removable s b := by
  classical
  have many : 2 ≤ (s.filter (Removable s)).card := by
    by_contra h
    have hh : 2 ≤ (s \ s.filter (Removable s)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := pair_in hh
    simp only [Finset.mem_sdiff, Finset.mem_filter] at ha hb
    have hba : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb.1⟩
    have hrest : 2 ≤ ((s.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem ha.1, hs]
    obtain ⟨x, hx, y, hy, hxy⟩ := pair_in hrest
    simp only [Finset.mem_erase] at hx hy
    have h₁ := dependent_triple n hp hi nz inv ha.1 hb.1 hx.2.2 hy.2.2 hxy hx.2.1
      hy.2.1 hx.1 hy.1 hab (fun g => ha.2 ⟨ha.1, g⟩)
    have h₂ := dependent_triple n hp hi nz inv hb.1 ha.1 hx.2.2 hy.2.2 hxy hx.1
      hy.1 hx.2.1 hy.2.1 hab.symm (fun g => hb.2 ⟨hb.1, g⟩)
    exact hab (h₂.symm.trans h₁)
  obtain ⟨a, ha, b, hb, hab⟩ := pair_in many
  rw [Finset.mem_filter] at ha hb
  exact ⟨a, ha.1, b, hb.1, hab, ha.2, hb.2⟩

end Alspach8Reg.Binary
