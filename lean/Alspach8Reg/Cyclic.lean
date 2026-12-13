module

public import Alspach8Reg.Ordinary

@[expose] public section

namespace Alspach8Reg

variable {A : Type} [AddCommGroup A] [Fintype A] {k : ℕ}

def orbit (x : A) (i : Fin (addOrderOf x)) : A := i.val • x

def Generates (x : A) : Prop := Function.Surjective (orbit x)

theorem orbit_next (x : A) (i : Fin (addOrderOf x)) :
    orbit x i + x = orbit x (cycNext (addOrderOf_pos x) i) := by
  change i.val • x + x = ((i.val + 1) % addOrderOf x) • x
  rw [← succ_nsmul]
  by_cases h : i.val + 1 < addOrderOf x
  · rw [Nat.mod_eq_of_lt h]
  · rw [show i.val + 1 = addOrderOf x by omega, Nat.mod_self, zero_smul,
      addOrderOf_nsmul_eq_zero]

omit [Fintype A] in
theorem orbit_injective (x : A) : Function.Injective (orbit x) := by
  have aux : ∀ a b : ℕ, a < b → b < addOrderOf x → a • x ≠ b • x := by
    intro a b hab hb he
    have h : (b - a) • x = 0 := by
      apply add_left_cancel (a := a • x)
      rw [← add_smul, Nat.add_sub_of_le hab.le, he, add_zero]
    have hd := (addOrderOf_dvd_iff_nsmul_eq_zero).mpr h
    have := Nat.le_of_dvd (by omega : 0 < b - a) hd
    omega
  intro i j hij
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact (aux _ _ h j.isLt hij).elim
  · exact Fin.ext h
  · exact (aux _ _ h i.isLt hij.symm).elim

theorem generates_iff_card (x : A) : Generates x ↔ addOrderOf x = Fintype.card A := by
  have hc : Fintype.card (Fin (addOrderOf x)) = addOrderOf x := Fintype.card_fin _
  constructor
  · intro h
    exact hc.symm.trans (Fintype.card_congr (Equiv.ofBijective _ ⟨orbit_injective x, h⟩))
  · intro h
    exact bijective_of_injection (orbit x)
      ⟨orbit_injective x, hc.trans h⟩ |>.2

theorem ordinary_order {x : A} (hx : x + x ≠ 0) : 3 ≤ addOrderOf x := by
  have h := addOrderOf_pos x
  have hz := addOrderOf_nsmul_eq_zero x
  by_contra hn
  rcases (show addOrderOf x = 1 ∨ addOrderOf x = 2 by omega) with he | he
  · rw [he, one_smul] at hz
    exact ordinary_ne_zero hx hz
  · rw [he, two_nsmul] at hz
    exact hx hz

theorem generates_of_multiples (x : A) (h : ∀ y, ∃ n : ℕ, n • x = y) : Generates x := by
  intro y
  obtain ⟨n, rfl⟩ := h y
  refine ⟨⟨n % addOrderOf x, Nat.mod_lt _ (addOrderOf_pos x)⟩, ?_⟩
  change (n % addOrderOf x) • x = n • x
  conv => rhs; rw [← Nat.mod_add_div n (addOrderOf x)]
  rw [add_smul, mul_comm (addOrderOf x), mul_smul, addOrderOf_nsmul_eq_zero, smul_zero,
    add_zero]

theorem generates_of_coincident (L : LabelledOrdinaryCayley A k) (x : A)
    (hc : ∀ j, Coincident (L.dirs j) x) : Generates x := by
  have neg : ∃ n : ℕ, n • x = -x := by
    refine ⟨addOrderOf x - 1, eq_neg_iff_add_eq_zero.mpr ?_⟩
    rw [← succ_nsmul, Nat.sub_add_cancel (addOrderOf_pos x), addOrderOf_nsmul_eq_zero]
  apply generates_of_multiples
  intro y
  have r := L.connected 0 y
  induction r with
  | refl => exact ⟨0, zero_smul _ _⟩
  | @tail a b _ h ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := neg
    obtain ⟨j, hj⟩ := h
    have hstep : b = a + x ∨ b = a + -x := by
      rcases hc j with he | he <;> rw [he] at hj
      · exact hj.elim (fun h => .inl h.symm)
          (fun h => .inr (by rw [← h, add_neg_cancel_right]))
      · exact hj.elim (fun h => .inr h.symm)
          (fun h => .inl (by rw [← h, neg_add_cancel_right]))
    rcases hstep with h | h
    · exact ⟨n + 1, by rw [succ_nsmul, hn, h]⟩
    · exact ⟨n + m, by rw [add_smul, hn, hm, h]⟩

omit [Fintype A] in
theorem connected_of_generator {d : Fin k → A} (i : Fin k) (h : Generates (d i)) :
    ∀ x y, OrdinaryReach d x y := by
  intro x y
  obtain ⟨j, hj⟩ := h (y - x)
  have aux (n : ℕ) : OrdinaryReach d x (x + n • d i) := by
    induction n with
    | zero => rw [zero_smul, add_zero]
    | succ n ih =>
      exact .tail ih ⟨i, .inl (by rw [succ_nsmul, add_assoc])⟩
  have he : x + j.val • d i = y := by
    change x + orbit (d i) j = y
    rw [hj, add_comm, sub_add_cancel]
  exact he ▸ aux j.val

theorem natural_tours (L : LabelledOrdinaryCayley A k) (hk : 0 < k)
    (hg : ∀ j, Generates (L.dirs j)) : HasLabelledKHamiltonDecomp A k L := by
  have hc (j) := (generates_iff_card _).mp (hg j)
  have hn : 3 ≤ Fintype.card A :=
    (ordinary_order (L.dirs_not_two_torsion ⟨0, hk⟩)).trans_eq (hc _)
  let t (j : Fin k) (i : Fin (Fintype.card A)) := i.val • L.dirs j
  have bij (j) : Function.Bijective (t j) :=
    (show Function.Bijective (orbit (L.dirs j)) from ⟨orbit_injective _, hg j⟩).comp
      (finCongr (hc j).symm).bijective
  refine ⟨by omega, t, fun j i => (j, t j i), bij, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨j, i⟩ ⟨l, a⟩ h
    change (j, t j i) = (l, t l a) at h
    obtain ⟨rfl, hia⟩ := Prod.mk.inj h
    exact Prod.ext rfl ((bij j).1 hia)
  · rintro ⟨j, x⟩
    obtain ⟨i, rfl⟩ := (bij j).2 x
    exact ⟨(j, i), rfl⟩
  · intro j i
    refine .inl ⟨rfl, ?_⟩
    change ((i.val + 1) % Fintype.card A) • L.dirs j = i.val • L.dirs j + L.dirs j
    exact (congrArg (fun n => ((i.val + 1) % n) • L.dirs j) (hc j).symm).trans
      (orbit_next (L.dirs j) (Fin.cast (hc j).symm i)).symm

theorem repeated_tours (L : LabelledOrdinaryCayley A k) (hk : 0 < k)
    (h : ∀ i j, Coincident (L.dirs i) (L.dirs j)) : HasLabelledKHamiltonDecomp A k L :=
  natural_tours L hk (fun j => generates_of_coincident L _ (fun i => h i j))

end Alspach8Reg
