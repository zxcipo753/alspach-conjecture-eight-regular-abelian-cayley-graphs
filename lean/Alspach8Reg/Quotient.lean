module

public import Alspach8Reg.Collision

@[expose] public section

namespace Alspach8Reg

variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q]

def InCycle (x y : A) : Prop := ∃ n : ℕ, n • x = y

theorem InCycle.refl (x : A) : InCycle x x := ⟨1, one_smul _ _⟩

theorem InCycle.trans {x y z : A} (h : InCycle x y) (g : InCycle y z) : InCycle x z := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨m, rfl⟩ := g
  exact ⟨m * n, mul_smul _ _ _⟩

structure Projection (x : A) (Q : Type) [AddCommGroup Q] where
  map : A →+ Q
  onto : Function.Surjective map
  zero : ∀ y, map y = 0 ↔ InCycle x y

variable [Fintype A]

def cyclicSubgroup (x : A) : AddSubgroup A where
  carrier := {y | InCycle x y}
  zero_mem' := ⟨0, zero_smul _ _⟩
  add_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, add_smul _ _ _⟩
  neg_mem' := by
    rintro _ ⟨m, rfl⟩
    have hx : (addOrderOf x - 1) • x = -x := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← succ_nsmul, Nat.sub_add_cancel (addOrderOf_pos x), addOrderOf_nsmul_eq_zero]
    exact ⟨m * (addOrderOf x - 1), by rw [mul_smul, hx, smul_neg]⟩

theorem project (x : A) :
    ∃ (B : Type) (grp : AddCommGroup B) (_ : Fintype B), Nonempty (@Projection A _ x B grp) := by
  classical
  let H := cyclicSubgroup x
  let π := QuotientAddGroup.mk' H
  have onto : Function.Surjective π := by
    intro q
    refine Quotient.inductionOn q ?_
    intro y
    exact ⟨y, rfl⟩
  let ft := Fintype.ofSurjective π onto
  refine ⟨A ⧸ H, inferInstance, ft, ⟨π, onto, ?_⟩⟩
  intro y
  exact QuotientAddGroup.eq_zero_iff y

theorem InCycle.to_orbit {x y : A} (h : InCycle x y) : ∃ i, orbit x i = y := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨⟨n % addOrderOf x, Nat.mod_lt _ (addOrderOf_pos x)⟩, ?_⟩
  change (n % addOrderOf x) • x = n • x
  conv => rhs; rw [← Nat.mod_add_div n (addOrderOf x)]
  rw [add_smul, mul_comm (addOrderOf x), mul_smul, addOrderOf_nsmul_eq_zero, smul_zero, add_zero]

noncomputable def dirIndex (x : A) := Fintype.card A / addOrderOf x

theorem size_index (x : A) : addOrderOf x * dirIndex x = Fintype.card A :=
  Nat.mul_div_cancel' (addOrderOf_dvd_card (x := x))

theorem index_pos (x : A) : 0 < dirIndex x := by
  have := Fintype.card_pos (α := A)
  by_contra! h
  have eq := size_index x
  rw [show dirIndex x = 0 by omega, mul_zero] at eq
  omega

theorem index_one (x : A) : dirIndex x = 1 ↔ Generates x := by
  rw [generates_iff_card]
  have h := size_index x
  constructor
  · intro he
    rwa [he, mul_one] at h
  · intro he
    exact Nat.eq_of_mul_eq_mul_left (addOrderOf_pos x) (by rw [h, mul_one, he])

theorem InCycle.index_dvd {x y : A} (h : InCycle x y) : dirIndex x ∣ dirIndex y := by
  obtain ⟨n, rfl⟩ := h
  have hd : addOrderOf (n • x) ∣ addOrderOf x := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, Nat.eq_of_mul_eq_mul_left (addOrderOf_pos (n • x)) ?_⟩
  rw [size_index, Nat.mul_comm (dirIndex x), ← Nat.mul_assoc, ← hc, size_index]

theorem InCycle.reverse {x y : A} (h : InCycle x y) (eq : dirIndex x = dirIndex y) :
    InCycle y x := by
  have he : addOrderOf x = addOrderOf y := by
    apply Nat.eq_of_mul_eq_mul_right (index_pos x)
    rw [size_index, eq, size_index]
  have maps (i : Fin (addOrderOf y)) : ∃ j, orbit x j = orbit y i :=
    (h.trans ⟨i.val, rfl⟩).to_orbit
  choose f hf using maps
  have inj : Function.Injective f := by
    intro i j hij
    apply orbit_injective y
    rw [← hf, ← hf, hij]
  have bij := bijective_of_injection f ⟨inj, by simp [he]⟩
  obtain ⟨j, hj⟩ := (InCycle.refl x).to_orbit
  obtain ⟨i, rfl⟩ := bij.2 j
  exact ⟨i.val, (hf i).symm.trans hj⟩

namespace Projection

variable {x : A} (π : Projection x Q)

include π in
theorem card [Fintype Q] : Fintype.card Q = dirIndex x := by
  choose rep hr using π.onto
  let f (z : Fin (addOrderOf x) × Q) := orbit x z.1 + rep z.2
  have image (i q) : π.map (f (i, q)) = q := by
    change π.map (orbit x i + rep q) = q
    rw [map_add, (π.zero (orbit x i)).mpr ⟨i.val, rfl⟩, hr, zero_add]
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i, q⟩ ⟨j, r⟩ he
      have hqr : q = r := (image i q).symm.trans ((congrArg π.map he).trans (image j r))
      subst r
      exact Prod.ext (orbit_injective x (add_right_cancel he)) rfl
    · intro a
      have h : π.map (a - rep (π.map a)) = 0 := by rw [map_sub, hr, sub_self]
      obtain ⟨i, hi⟩ := ((π.zero _).mp h).to_orbit
      exact ⟨(i, π.map a), by change orbit x i + rep _ = a; rw [hi, sub_add_cancel]⟩
  have size := Fintype.card_congr (Equiv.ofBijective _ bij)
  rw [Fintype.card_prod, Fintype.card_fin] at size
  exact Nat.eq_of_mul_eq_mul_left (addOrderOf_pos x) (size.trans (size_index x).symm)

omit [Fintype A] in
theorem connected {k b : ℕ} (L : LabelledOrdinaryCayley A k)
    (e : Fin b → Fin k) (outside : ∀ i, π.map (L.dirs i) ≠ 0 → ∃ j, e j = i) :
    ∀ a z, OrdinaryReach (fun j => π.map (L.dirs (e j))) a z := by
  intro a z
  obtain ⟨u, rfl⟩ := π.onto a
  obtain ⟨v, rfl⟩ := π.onto z
  have r := L.connected u v
  induction r with
  | refl => exact .refl
  | @tail y z _ h ih =>
    obtain ⟨i, hi⟩ := h
    have step : π.map y + π.map (L.dirs i) = π.map z ∨
        π.map z + π.map (L.dirs i) = π.map y := by
      rw [← map_add, ← map_add]
      exact hi.imp (congrArg π.map) (congrArg π.map)
    by_cases hz : π.map (L.dirs i) = 0
    · rw [hz, add_zero, add_zero] at step
      rw [show π.map z = π.map y from step.elim Eq.symm id]
      exact ih
    · obtain ⟨j, rfl⟩ := outside i hz
      exact .tail ih ⟨j, step⟩

end Projection

end Alspach8Reg
