module

public import Alspach8Reg.Distribution
public import Alspach8Reg.LargeBaseLift

@[expose] public section

namespace Alspach8Reg

variable {A : Type} [AddCommGroup A] [Fintype A] {k : ℕ}

/-- The number of exterior circuits in the stack is the index of its
exterior generator. Both factors of the order are obtained from the
return in the original group, including a zero return. -/
theorem axis_index {x y : A} (span : PairSpans x y) :
    addOrderOf x / addOrderOf (dirIndex x • y) = dirIndex y := by
  obtain ⟨Q,grp,ft,⟨π⟩⟩ := project x
  let _ : AddCommGroup Q := grp
  let _ : Fintype Q := ft
  have gen : Generates (π.map y) := by
    apply generates_of_multiples
    intro q
    obtain ⟨u,rfl⟩ := π.onto q
    obtain ⟨a,b,rfl⟩ := span u
    refine ⟨b,?_⟩
    rw [map_add,map_nsmul,map_nsmul,(π.zero x).mpr (InCycle.refl _),smul_zero,zero_add]
  have period := ((generates_iff_card _).mp gen).trans π.card
  have dvd : dirIndex x ∣ addOrderOf y := by
    rw [← period]
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
  let a := addOrderOf (dirIndex x • y)
  have pos : 0 < a := addOrderOf_pos _
  have fact : dirIndex x * a = addOrderOf y := by
    apply Nat.dvd_antisymm
    · obtain ⟨b,hb⟩ := dvd
      rw [hb]
      apply Nat.mul_dvd_mul_left
      apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      rw [← mul_smul,Nat.mul_comm,← hb,addOrderOf_nsmul_eq_zero]
    · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      rw [Nat.mul_comm,mul_smul]
      exact addOrderOf_nsmul_eq_zero _
  have eq : addOrderOf x = a * dirIndex y := by
    apply Nat.eq_of_mul_eq_mul_left (index_pos x)
    rw [← Nat.mul_assoc,fact,Nat.mul_comm (dirIndex x),size_index,size_index]
  change addOrderOf x / a = _
  rw [eq,Nat.mul_div_cancel_left _ pos]

omit [Fintype A] in
theorem generates_after_projection {Q : Type} [AddCommGroup Q] [Fintype Q]
    {x y : A} (π : Projection y Q) (span : PairSpans x y)
    {a : A} (h : InCycle a x) : Generates (π.map a) := by
  apply generates_of_multiples
  intro q
  obtain ⟨v,rfl⟩ := π.onto q
  obtain ⟨i,j,rfl⟩ := span v
  obtain ⟨n,hn⟩ := h
  refine ⟨i*n,?_⟩
  rw [map_add,map_nsmul,map_nsmul,(π.zero y).mpr (InCycle.refl _),smul_zero,add_zero,
    mul_smul,← map_nsmul,hn]

/-- Interchanging the two axes uses natural tours on the quotient. Every
inner label projects to a generator, even in a stack with repetitions. -/
theorem axis_bundle (L : LabelledOrdinaryCayley A (k+1)) (i j : Fin (k+1))
    (minimal : Minimum L i) (inside : ∀ l, l ≠ j → InCycle (L.dirs i) (L.dirs l))
    (hk : 0 < k) (hn : 3 ≤ dirIndex (L.dirs j))
    (lift : HasRotationBundleDecomp (k+1) (addOrderOf (L.dirs j)) (dirIndex (L.dirs j))) :
    HasLabelledKHamiltonDecomp A (k+1) L := by
  classical
  obtain ⟨Q,grp,ft,⟨π⟩⟩ := project (L.dirs j)
  let _ : AddCommGroup Q := grp
  let _ : Fintype Q := ft
  rw [← π.card] at lift hn
  let perm := Equiv.swap (0 : Fin (k+1)) j
  have zero : perm 0 = j := Equiv.swap_apply_left _ _
  let t (a : Fin k) := perm a.succ
  have different (a) : t a ≠ j :=
    fun h => Fin.succ_ne_zero a (perm.injective (h.trans zero.symm))
  let g (a) := π.map (L.dirs (t a))
  have gen (a) : Generates (g a) :=
    generates_after_projection π (stack_spans L inside) (minimal _ (inside _ (different a)))
  have ord (a) : g a + g a ≠ 0 := by
    intro bad
    have div : addOrderOf (g a) ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by rw [two_nsmul,bad])
    rw [(generates_iff_card _).mp (gen a)] at div
    have := Nat.le_of_dvd (by decide : 0 < 2) div
    omega
  have covers (l) (h : π.map (L.dirs l) ≠ 0) : ∃ a, t a = l := by
    obtain ⟨a,rfl⟩ := perm.surjective l
    cases a using Fin.cases with
    | zero => rw [zero] at h; exact (h ((π.zero _).mpr (InCycle.refl _))).elim
    | succ a => exact ⟨a,rfl⟩
  let P : LabelledOrdinaryCayley Q k := ⟨g,ord,π.connected L t covers⟩
  let E : Exterior L j π k :=
    ⟨t,fun _ _ e => Fin.ext (Nat.succ.inj (congrArg Fin.val (perm.injective e))),P,fun _ => rfl,covers⟩
  have minj : Minimum L j := by
    intro l h
    obtain ⟨a,rfl⟩ := perm.surjective l
    cases a using Fin.cases with
    | zero => rw [zero]; exact .refl _
    | succ a => exact (ordinary_ne_zero (ord a) ((π.zero _).mpr h)).elim
  obtain ⟨b,U,R,size,back⟩ := E.reorder minj hn (natural_tours P hk gen)
  have eq : b = 1 := by omega
  subst b
  exact back (bundle_coordinates U R hn lift)

def AxisRoom (k w N : ℕ) : Prop := 3 + 3 * pieces w * (k-3) + pieces w ≤ N/3

theorem axis_small {w N : ℕ} (hk : 3 ≤ k) (hw : 19 ≤ w) (ow : Odd w)
    (lower : 9*(max k 4-2)+1 ≤ N) (h : Rough N (max k 4)) (no : ¬ AxisRoom k w N) :
    Nat.Prime N ∧ N < 60 * (k-2) := by
  unfold AxisRoom at no
  have bound := piece_count (w := w) (by omega) ow (by omega)
  have upper := Nat.mul_le_mul_right (k-3) (Nat.mul_le_mul_left 3 bound)
  have small : N < 60*(k-2) := by omega
  refine ⟨?_,small⟩
  by_contra bad
  have sqr := h.square ⟨by omega,bad⟩
  have a : 19 ≤ 9*(max k 4-2)+1 := by omega
  have := Nat.mul_le_mul_left (9*(max k 4-2)+1) a
  rw [sq] at sqr
  omega

end Alspach8Reg
