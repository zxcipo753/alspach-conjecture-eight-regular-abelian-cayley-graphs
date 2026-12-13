module

public import Alspach8Reg.StackProduct
public import Alspach8Reg.UnitStack
public import Alspach8Reg.StackAxis

@[expose] public section

namespace Alspach8Reg

variable {A : Type} [AddCommGroup A] [Fintype A] {k : ℕ}

structure Stack (L : LabelledOrdinaryCayley A k) where
  first : Fin k
  outer : Fin k
  minimal : Minimum L first
  outside : ¬ InCycle (L.dirs first) (L.dirs outer)
  inside : ∀ a, a ≠ outer → InCycle (L.dirs first) (L.dirs a)

namespace Stack

variable {L : LabelledOrdinaryCayley A k} (S : Stack L)

noncomputable def w := addOrderOf (L.dirs S.first)
noncomputable def N := dirIndex (L.dirs S.first)
noncomputable def seam := S.N • L.dirs S.outer

/-- The cosets of the return translation index the exterior circuits. -/
noncomputable def count := S.w / addOrderOf S.seam

theorem coordinates (h : Rough (Fintype.card A) (max k 4)) :
    InCycle (L.dirs S.first) S.seam ∧ (S.seam = 0 → addOrderOf (L.dirs S.outer) = S.N) :=
  stack_return L S.outside S.inside (le_max_right _ _) h

theorem count_mul (h : Rough (Fintype.card A) (max k 4)) :
    S.count * addOrderOf S.seam = S.w := by
  have d : addOrderOf S.seam ∣ S.w := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    obtain ⟨a, ha⟩ := (S.coordinates h).1
    rw [← ha, smul_comm, w, addOrderOf_nsmul_eq_zero, smul_zero]
  exact Nat.div_mul_cancel d

theorem period_gt (S : Stack L) : 1 < S.N := by
  have pos : 0 < S.N := index_pos _
  by_contra! h
  have g := (index_one (L.dirs S.first)).mp (show S.N = 1 by omega)
  obtain ⟨i, hi⟩ := g (L.dirs S.outer)
  exact S.outside ⟨i.val, hi⟩

theorem count_bounds (h : Rough (Fintype.card A) (max k 4)) (nonzero : S.seam ≠ 0)
    (notUnit : S.count ≠ 1) :
    1 < S.count ∧ S.count < S.w ∧ 3 * (S.count + 3 * (k - 1 - 2)) < S.w := by
  have hw : Rough S.w (max k 4) :=
    h.inherit (addOrderOf_dvd_card (x := L.dirs S.first)) (le_refl _)
  have eq := S.count_mul h
  have rw' := hw.inherit (show addOrderOf S.seam ∣ S.w from
    ⟨S.count, eq.symm.trans (Nat.mul_comm _ _)⟩) (le_refl _)
  have rt := hw.inherit (show S.count ∣ S.w from ⟨_, eq.symm⟩) (le_refl _)
  have pos : 0 < S.w := addOrderOf_pos _
  have cp : 1 < S.count := by
    by_contra! hc
    rw [show S.count = 0 by omega, zero_mul] at eq
    omega
  have sp : 1 < addOrderOf S.seam := by
    have := addOrderOf_pos S.seam
    by_contra! hs
    have hz := addOrderOf_nsmul_eq_zero S.seam
    rw [show addOrderOf S.seam = 1 by omega, one_smul] at hz
    exact nonzero hz
  have c := rt.lower cp
  have a := rw'.lower sp
  have bd : (9 * (max k 4 - 2) + 1) ^ 2 ≤ S.w := by
    rw [sq]
    exact (Nat.mul_le_mul c a).trans_eq eq
  have le := intermediate_stack (k := max k 4) (t := S.count) (s := k - 1)
    (le_max_right _ _) (by omega) bd ((Nat.mul_le_mul_left S.count a).trans_eq eq)
  exact ⟨cp, by omega, le⟩

theorem axis : S.count = dirIndex (L.dirs S.outer) :=
  axis_index (stack_spans L S.inside)

theorem switch_axis (hk : 3 ≤ k) (hn : 3 ≤ S.count)
    (lift : HasRotationBundleDecomp k (addOrderOf (L.dirs S.outer)) S.count) :
    HasLabelledKHamiltonDecomp A k L := by
  rw [S.axis] at hn lift
  cases k with
  | zero => omega
  | succ b => exact axis_bundle L S.first S.outer S.minimal S.inside (by omega) hn lift

end Stack

def StackResult (L : LabelledOrdinaryCayley A k) :=
  Nonempty (FactorPlan (labelledEdgeGraph A L.dirs) k)

/-- The two remaining switching constructions, with explicit width and
period tests. The simple zero-seam product uses no field of this structure. -/
structure StackRouting : Prop where
  intermediate : ∀ (A : Type) [AddCommGroup A] [Fintype A] (k : ℕ)
    (L : LabelledOrdinaryCayley A k) (S : Stack L), 4 ≤ k → Rough (Fintype.card A) k →
    Odd S.N → 3 ≤ S.N →
    Odd S.count → 1 < S.count → S.count < S.w →
    3 * (S.count + 3 * (k - 1 - 2)) < S.w →
    Nat.Prime S.count → S.count < 60*(k-2) → ¬ AxisRoom k (addOrderOf (L.dirs S.outer)) S.count →
    Paths.FreePaths S.w (k-2) S.count → StackResult L
  repeated : ∀ (A : Type) [AddCommGroup A] [Fintype A] (k : ℕ)
    (L : LabelledOrdinaryCayley A k) (S : Stack L), 4 ≤ k → Rough (Fintype.card A) k →
    S.seam = 0 →
    ¬ DistinctDirections L.dirs → Odd S.N → Odd S.w → 19 ≤ S.N → 19 ≤ S.w →
    Nat.Prime S.w → S.w < 60*(k-2) → ¬ AxisRoom k S.N S.w →
    Paths.ZeroSeamPlan S.w S.N (k-2) → StackResult L

theorem stack_solve (st : Stong91Hypothesis) (route : StackRouting) (pools : PoolRouting)
    (four : 4 ≤ k)
    (h : Rough (Fintype.card A) (max k 4)) (L : LabelledOrdinaryCayley A k)
    (i : Fin k) (minimal : Minimum L i) (one : OneOutside L i) :
    HasLabelledKHamiltonDecomp A k L := by
  classical
  have hk : 3 ≤ k := by omega
  have bound : Rough (Fintype.card A) k := by rwa [max_eq_left four] at h
  obtain ⟨j, out, ins⟩ := one
  let S : Stack L := ⟨i, j, minimal, out, ins⟩
  have rw' : Rough S.w (max k 4) := h.inherit (addOrderOf_dvd_card (x := L.dirs i)) (le_refl _)
  have rn : Rough S.N (max k 4) := h.index _
  have w : 9 * (max k 4 - 2) + 1 ≤ S.w := h.width (L.dirs_not_two_torsion i)
  have n := rn.lower S.period_gt
  have on' := rn.odd (le_max_right _ _)
  have ow := rw'.odd (le_max_right _ _)
  have extract (a : StackResult L) : HasLabelledKHamiltonDecomp A k L := by
    obtain ⟨P⟩ := a
    apply P.tours
    exact (show 2 ≤ addOrderOf (L.dirs i) by change 2 ≤ S.w; omega).trans
      (Nat.le_of_dvd Fintype.card_pos (addOrderOf_dvd_card))
  by_cases u : S.count = 1
  · have eq := S.count_mul h
    rw [u,one_mul] at eq
    exact unit_stack L i j minimal ins (show 3 ≤ S.N by omega) on' eq
      (show 9 * (k-2) < S.w by omega)
  have cnt : 1 < S.count := by
    have pos : 0 < dirIndex (L.dirs S.outer) := index_pos _
    rw [← S.axis] at pos
    omega
  have rc : Rough S.count (max k 4) := by rw [S.axis]; exact h.index _
  have lb := rc.lower cnt
  have oc := rc.odd (le_max_right _ _)
  have ry := h.inherit (addOrderOf_dvd_card (x := L.dirs S.outer)) (le_refl _)
  have oy := ry.odd (le_max_right _ _)
  have hy : 19 ≤ addOrderOf (L.dirs S.outer) := by
    have := h.width (L.dirs_not_two_torsion S.outer)
    omega
  by_cases room : AxisRoom k (addOrderOf (L.dirs S.outer)) S.count
  · apply S.switch_axis hk (by omega)
    have lifted := lem_pools (d := k-2) pools (by omega) (by omega : 11 ≤ addOrderOf (L.dirs S.outer))
      oy oc (by unfold AxisRoom at room; rwa [show k-2-1 = k-3 by omega])
    rwa [show k-2+2 = k by omega] at lifted
  obtain ⟨prime,small⟩ := axis_small hk hy oy lb rc room
  by_cases z : S.seam = 0
  · by_cases dis : DistinctDirections L.dirs
    · exact stack_product st L hk dis i j ins minimal ((S.coordinates h).2 z)
        (stong_threshold (k := max k 4) (le_max_right _ _) (by omega) w)
    have width : S.count = S.w := by
      have eq := S.count_mul h
      rw [z,addOrderOf_zero,mul_one] at eq
      exact eq
    rw [width] at prime small room
    rw [(S.coordinates h).2 z] at room
    exact extract (route.repeated A k L S four bound z dis on' ow (by omega) (by omega)
      prime small room (Paths.zero_seam_plan (by omega) (by omega) (by omega) (by omega) ow on'))
  obtain ⟨a,b,c⟩ := S.count_bounds h z u
  exact extract (route.intermediate A k L S four bound on' (by omega) oc a b c prime small room
    (Paths.free_paths (by omega)))

end Alspach8Reg
