module

public import Alspach8Reg.LargeBaseLift
public import Alspach8Reg.Distribution
public import Alspach8Reg.Ordinary

@[expose] public section

namespace Alspach8Reg

variable {A : Type} [AddCommGroup A] [Fintype A]

def LiftRange (w N : ℕ) : Prop :=
  LargeRange 4 w N ∨ (w = 4 ∨ w = 6 ∨ w = 8) ∧ 13 ≤ N ∧ N ≤ 76

theorem LiftRange.columns {w N : ℕ} (h : LiftRange w N) : 3 ≤ N := by
  unfold LiftRange LargeRange at h
  omega

theorem LiftRange.lift {w N : ℕ} (h : LiftRange w N) (hw : 3 ≤ w)
    (large : LargeBase) (certs : Alspach8RegFiniteCerts) : HasRotationBundleDecomp 4 w N := by
  rcases h with h | ⟨width,lo,hi⟩
  · exact large 4 w N (by decide) hw h
  · exact certs.compact w N width lo hi

/-- A large or compact cyclic fibre with three ordinary projected labels.
The mark can be used even when the projected pairs are repeated. -/
def Liftable (L : LabelledOrdinaryCayley A 4) : Prop :=
  ∃ i : Fin 4, LiftRange (addOrderOf (L.dirs i)) (dirIndex (L.dirs i)) ∧
    Minimum L i ∧ ∃ (Q : Type) (grp : AddCommGroup Q) (ft : Fintype Q),
      let _ : AddCommGroup Q := grp
      let _ : Fintype Q := ft
      ∃ (π : Projection (L.dirs i) Q) (E : Exterior L i π 3),
        ¬ IsOrderFourParityException Q E.projected

theorem from_projection (large : LargeBase) (certs : Alspach8RegFiniteCerts)
    (sextic : SpecGate.collision_quotient) (L : LabelledOrdinaryCayley A 4)
    (ok : Liftable L) : HasLabelledKHamiltonDecomp A 4 L := by
  classical
  obtain ⟨i,range,minimal,Q,grp,ft,π,E,parity⟩ := ok
  let _ : AddCommGroup Q := grp
  let _ : Fintype Q := ft
  rw [← π.card] at range
  have tours := sextic Q E.projected parity
  obtain ⟨a,U,R,size,back⟩ := E.reorder minimal range.columns tours
  have eq : a = 1 := by omega
  subst a
  exact back (bundle_coordinates U R range.columns
    (range.lift (ordinary_order (L.dirs_not_two_torsion i)) large certs))

/-- A sufficient test in the original group. Excluding the fourth multiple
excludes loops, involutions and the parity exception simultaneously. -/
theorem lift_test (L : LabelledOrdinaryCayley A 4) (i : Fin 4)
    (range : LiftRange (addOrderOf (L.dirs i)) (dirIndex (L.dirs i)))
    (outside : ∀ j, j ≠ i → ¬ InCycle (L.dirs i) (4 • L.dirs j)) : Liftable L := by
  classical
  obtain ⟨Q,grp,ft,⟨π⟩⟩ := project (L.dirs i)
  let _ : AddCommGroup Q := grp
  let _ : Fintype Q := ft
  have nz (j) (ne : j ≠ i) : 4 • π.map (L.dirs j) ≠ 0 := by
    rw [← map_nsmul]
    exact fun h => outside j ne ((π.zero _).mp h)
  have minimal : Minimum L i := by
    intro j h
    by_cases he : j = i
    · rw [he]; exact .refl _
    · exact (outside j he (h.trans ⟨4,rfl⟩)).elim
  let e := Equiv.swap (0 : Fin 4) i
  have zero : e 0 = i := Equiv.swap_apply_left _ _
  let t (j : Fin 3) := e j.succ
  have diff (j) : t j ≠ i := by
    rw [← zero]
    exact e.injective.ne (Fin.succ_ne_zero j)
  have covers (j) (h : π.map (L.dirs j) ≠ 0) : ∃ a, t a = j := by
    obtain ⟨a,rfl⟩ := e.surjective j
    cases a using Fin.cases with
    | zero => rw [zero] at h; exact (h ((π.zero _).mpr (InCycle.refl _))).elim
    | succ a => exact ⟨a,rfl⟩
  let d (j) := π.map (L.dirs (t j))
  have ordinary (j) : d j + d j ≠ 0 := by
    intro h
    apply nz _ (diff j)
    change 4 • d j = 0
    rw [show (4 : ℕ) = 2+2 by decide,add_smul,two_nsmul,h,zero_add]
  let P : LabelledOrdinaryCayley Q 3 := ⟨d,ordinary,π.connected L t covers⟩
  let E : Exterior L i π 3 :=
    ⟨t,fun _ _ g => Fin.ext (Nat.succ.inj (congrArg Fin.val (e.injective g))),P,fun _ => rfl,covers⟩
  refine ⟨i,range,minimal,Q,grp,ft,π,E,?_⟩
  rintro ⟨j,_,_,_,_,_,_,hj,_⟩
  apply nz _ (diff j)
  change 4 • E.projected.dirs j = 0
  have h0 := addOrderOf_nsmul_eq_zero (E.projected.dirs j)
  rw [hj] at h0
  exact h0

def Peelable (L : LabelledOrdinaryCayley A 4) : Prop :=
  ∃ e : (Fin 1 ⊕ Fin 3) ≃ Fin 4, Generates (L.dirs (e (.inl 0))) ∧
    ∀ x y, OrdinaryReach (fun j => L.dirs (e (.inr j))) x y

theorem from_peeling (sextic : SpecGate.collision_quotient) (L : LabelledOrdinaryCayley A 4)
    (hd : DistinctDirections L.dirs) (ok : Peelable L) : HasLabelledKHamiltonDecomp A 4 L := by
  classical
  obtain ⟨e,gen,conn⟩ := ok
  apply peel_generator (k := 3) L _ gen e rfl conn
  intro P he
  apply sextic A P
  rintro ⟨i,j,_,ne,_,_,same,_⟩
  rw [he,he] at same
  exact ne (Sum.inr.inj (e.injective (hd _ _ same)))

def OrdinaryReduction (S : EightRegCayley A) : Prop :=
  ∃ L : LabelledOrdinaryCayley A 4, DistinctDirections L.dirs ∧
    (∀ x y, CayleyAdj S.gens x y ↔ OrdinaryAdj L.dirs x y) ∧ (Peelable L ∨ Liftable L)

theorem from_ordinary_reduction (large : LargeBase) (certs : Alspach8RegFiniteCerts)
    (sextic : SpecGate.collision_quotient) (S : EightRegCayley A)
    (ok : OrdinaryReduction S) : HasFourHamiltonDecomp A S := by
  obtain ⟨L,hd,adj,h⟩ := ok
  have dec := h.elim (from_peeling sextic L hd) (from_projection large certs sextic L)
  have low := ordinary_order (L.dirs_not_two_torsion 0)
  have hn := low.trans (Nat.le_of_dvd Fintype.card_pos (addOrderOf_dvd_card))
  exact HasEdgeIdKHamiltonDecomp.toSimple dec hn (labelled_simple L hd)
    (fun x y => (adj x y).trans (labelled_adj L x y))

end Alspach8Reg
