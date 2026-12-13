module

public import Alspach8Reg.StackCoordinates

@[expose] public section

namespace Alspach8Reg.Grid

abbrev Cell (m w : ℕ) := Fin m × Fin w

def rotate {w : ℕ} (hw : 0 < w) (r : ℕ) (x : Fin w) : Fin w :=
  ⟨(x.val + r) % w, Nat.mod_lt _ hw⟩

def advance {m w : ℕ} (hm : 2 ≤ m) (hw : 3 ≤ w) (φ : Fin w → Fin w)
    (c : Fin 3) (z : Cell m w) : Cell m w :=
  if c = 2 then
    (cycNext (by omega) z.1, if z.1.val + 1 < m then z.2 else φ z.2)
  else (z.1, cycNext (by omega) z.2)

def graph {m w : ℕ} (hm : 2 ≤ m) (hw : 3 ≤ w) (φ : Fin w → Fin w) :
    EdgeIdGraph (Cell m w) (Fin 3 × Cell m w) where
  ends p := (p.2, advance hm hw φ p.1 p.2)
  no_loops := by
    rintro ⟨c, z⟩ h
    change z = advance hm hw φ c z at h
    unfold advance at h
    split at h
    · exact cycNext_ne hm z.1 (congrArg Prod.fst h)
    · exact cycNext_ne (by omega) z.2 (congrArg Prod.snd h)

def Solved (m w r : ℕ) (hm : 2 ≤ m) (hw : 3 ≤ w) : Prop :=
  HasEdgeIdKHamiltonDecomp (graph hm hw (rotate (by omega) r)) 3

variable {A : Type} [AddCommGroup A] [Fintype A]

def coord (x y : A) (z : Cell (dirIndex x) (addOrderOf x)) :=
  z.1.val • y + orbit x z.2

theorem coordinates {x y : A} (h : PairSpans x y) :
    Function.Bijective (coord x y) ∧ InCycle x (dirIndex x • y) := by
  obtain ⟨Q, grp, ft, ⟨π⟩⟩ := project x
  let _ : AddCommGroup Q := grp
  let _ : Fintype Q := ft
  have zero : π.map x = 0 := (π.zero _).mpr (InCycle.refl _)
  have gen : Generates (π.map y) := by
    apply generates_of_multiples
    intro z
    obtain ⟨a, rfl⟩ := π.onto z
    obtain ⟨u, v, rfl⟩ := h a
    exact ⟨v, by rw [map_add, map_nsmul, map_nsmul, zero, smul_zero, zero_add]⟩
  have eq := ((generates_iff_card _).mp gen).trans π.card
  constructor
  · apply bijective_of_surjection _
    constructor
    · intro a
      obtain ⟨i, hi⟩ := gen (π.map a)
      have h0 : π.map (a - i.val • y) = 0 := by
        rw [map_sub, map_nsmul]
        exact sub_eq_zero.mpr hi.symm
      obtain ⟨j, hj⟩ := ((π.zero _).mp h0).to_orbit
      refine ⟨(i.cast eq, j), ?_⟩
      change i.val • y + orbit x j = a
      rw [hj, add_comm, sub_add_cancel]
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm, size_index]
  · apply (π.zero _).mp
    rw [map_nsmul, ← eq, addOrderOf_nsmul_eq_zero]

theorem advance_coord {x y : A} (hm : 2 ≤ dirIndex x) (hw : 3 ≤ addOrderOf x)
    (r : Fin (addOrderOf x)) (ret : dirIndex x • y = orbit x r)
    (c : Fin 3) (z : Cell (dirIndex x) (addOrderOf x)) :
    coord x y (advance hm hw (rotate (by omega) r.val) c z) =
      coord x y z + (if c = 2 then y else x) := by
  rcases z with ⟨i, j⟩
  unfold advance
  by_cases h : c = 2
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases hi : i.val + 1 < dirIndex x
    · rw [ite_eq_left hi]
      change ((i.val + 1) % dirIndex x) • y + orbit x j =
        i.val • y + orbit x j + y
      rw [Nat.mod_eq_of_lt hi, succ_nsmul, add_right_comm]
    · rw [ite_eq_right hi]
      change ((i.val + 1) % dirIndex x) • y +
        ((j.val + r.val) % addOrderOf x) • x = i.val • y + orbit x j + y
      have eq : i.val + 1 = dirIndex x := by omega
      rw [eq, Nat.mod_self, zero_smul, zero_add, add_right_comm, ← succ_nsmul, eq, ret]
      unfold orbit
      rw [add_comm (r.val • x), ← add_smul]
      generalize j.val + r.val = a
      conv => rhs; rw [← Nat.mod_add_div a (addOrderOf x)]
      rw [add_smul, Nat.mul_comm (addOrderOf x), mul_smul, addOrderOf_nsmul_eq_zero,
        smul_zero, add_zero]
  · rw [ite_eq_right h, ite_eq_right h]
    change i.val • y + orbit x (cycNext (by omega) j) = i.val • y + orbit x j + x
    rw [add_assoc, orbit_next]

/-- Reversal of a mark reindexes its physical edges by translating the tail. -/
theorem lift_iff {m w : ℕ} (hm : 2 ≤ m) (hw : 3 ≤ w) {φ : Fin w → Fin w}
    (L : LabelledOrdinaryCayley A 3) (f : Cell m w ≃ A) (e : Equiv.Perm (Fin 3))
    (d : Fin 3 → A) (agree : ∀ c, Coincident (d c) (L.dirs (e c)))
    (step : ∀ c z, f (advance hm hw φ c z) = f z + d c) :
    HasEdgeIdKHamiltonDecomp (graph hm hw φ) 3 ↔ HasLabelledKHamiltonDecomp A 3 L := by
  classical
  let shift (c : Fin 3) := if d c = L.dirs (e c) then (0 : A) else d c
  let g : (Fin 3 × Cell m w) ≃ Fin 3 × A :=
    { toFun := fun z => (e z.1, f z.2 + shift z.1)
      invFun := fun z => (e.symm z.1, f.symm (z.2 - shift (e.symm z.1)))
      left_inv := by rintro ⟨i, z⟩; simp
      right_inv := by rintro ⟨i, z⟩; simp }
  unfold HasLabelledKHamiltonDecomp
  apply edge_equiv f g
  rintro ⟨i, z⟩
  change SameUndirEdge (f z) (f (advance hm hw φ i z)) (f z + shift i)
    (f z + shift i + L.dirs (e i))
  rw [step]
  by_cases he : d i = L.dirs (e i)
  · exact .inl ⟨by simp [shift, he], by simp [shift, he]⟩
  · have g' := (agree i).resolve_left he
    refine .inr ⟨?_, ?_⟩
    · unfold shift
      rw [ite_eq_right he, g', neg_add_cancel_right]
    · unfold shift
      rw [ite_eq_right he]

theorem relabel {i j l : Fin 3} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
    ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j ∧ e 2 = l := by
  let t : Fin 3 → Fin 3 := ![i,j,l]
  have inj : Function.Injective t := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [t] <;> grind
  exact ⟨Equiv.ofBijective t ⟨inj, (Finite.injective_iff_surjective).mp inj⟩, rfl, rfl, rfl⟩

end Alspach8Reg.Grid
