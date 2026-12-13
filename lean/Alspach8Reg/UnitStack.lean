module

public import Alspach8Reg.UnitFibres

@[expose] public section

namespace Alspach8Reg

variable {A : Type} [AddCommGroup A] [Fintype A] {s d : ℕ}

/-- A full-order return translates transitively inside the cyclic fibre. -/
theorem generating_return {x t : A} [Fintype ↥(cyclicSubgroup x)] (h : InCycle x t)
    (ord : addOrderOf t = addOrderOf x) :
    Generates (⟨t,h⟩ : ↥(cyclicSubgroup x)) := by
  let a : ↥(cyclicSubgroup x) := ⟨t,h⟩
  let f (j : Fin (addOrderOf t)) : ↥(cyclicSubgroup x) := j.val • a
  have value (j) : (f j).val = orbit t j := by
    change (cyclicSubgroup x).subtype (j.val • a) = j.val • t
    rewrite [map_nsmul]
    rfl
  have inj : Function.Injective f := by
    intro i j e
    apply orbit_injective t
    rw [← value,← value,e]
  have size : Fintype.card (Fin (addOrderOf t)) = Fintype.card ↥(cyclicSubgroup x) := by
    rw [Fintype.card_fin,cycle_size,ord]
  apply generates_of_multiples
  intro z
  obtain ⟨j,hj⟩ := (bijective_of_injection f ⟨inj,size⟩).2 z
  exact ⟨j.val,hj⟩

theorem stack_bijection {x y : A} [Fintype ↥(cyclicSubgroup x)]
    (span : PairSpans x y) (period : dirIndex x = d+1) :
    Function.Bijective (fun z : Strip.Cell ↥(cyclicSubgroup x) d => z.1.val • y + z.2.val) := by
  apply bijective_of_surjection
  constructor
  · intro v
    obtain ⟨⟨i,j⟩,h⟩ := (Grid.coordinates span).1.2 v
    exact ⟨(i.cast period,⟨orbit x j,j.val,rfl⟩),h⟩
  · rw [Fintype.card_prod,Fintype.card_fin,cycle_size,← period,Nat.mul_comm,size_index]

theorem unit_stack_period (L : LabelledOrdinaryCayley A (s+1)) (i j : Fin (s+1))
    (minimal : Minimum L i) (inside : ∀ a, a ≠ j → InCycle (L.dirs i) (L.dirs a))
    (period : dirIndex (L.dirs i) = d+1) (hd : 0 < d) (even : d % 2 = 0)
    (ord : addOrderOf (dirIndex (L.dirs i) • L.dirs j) = addOrderOf (L.dirs i))
    (free : Paths.FreePaths (addOrderOf (L.dirs i)) s 0) :
    HasLabelledKHamiltonDecomp A (s+1) L := by
  classical
  let x := L.dirs i
  let y := L.dirs j
  let H := cyclicSubgroup x
  let perm := Equiv.swap (0 : Fin (s+1)) j
  have zero : perm 0 = j := Equiv.swap_apply_left _ _
  have inc (a : Fin s) := inside (perm a.succ)
    (fun h => Fin.succ_ne_zero a (perm.injective (h.trans zero.symm)))
  let g (a : Fin s) : H := ⟨L.dirs (perm a.succ),inc a⟩
  have gen (a) : Generates (g a) := full_in_subgroup _ (minimal _ (inc a))
  have ordinary (a) : g a + g a ≠ 0 :=
    fun eq => L.dirs_not_two_torsion _ (congrArg Subtype.val eq)
  obtain ⟨starts,placed⟩ := free H (cycle_size x) g ∅ (by simp)
  obtain ⟨P,hP⟩ := Strip.from_paths g starts ordinary gen
    (fun a b => placed.2 a (Finset.mem_univ _) b (Finset.mem_univ _))
  have span : PairSpans x y := stack_spans L inside
  have inH := (Grid.coordinates span).2
  let t : H := ⟨dirIndex x • y,inH⟩
  let φ := Strip.translation t
  have one : SingleOrbit φ := Strip.translation_one (generating_return inH ord)
  let f := Equiv.ofBijective _ (stack_bijection span period)
  let e := Equiv.prodCongr perm f
  have advance (z : Strip.Cell H d) :
      f (Strip.exterior φ d z) = f z + y := by
    rcases z with ⟨l,a⟩
    by_cases h : l.val < d
    · let m : Fin d := ⟨l.val,h⟩
      have eq : l = m.castSucc := Fin.ext rfl
      rw [eq,Strip.open_step]
      change (m.val+1) • y + a.val = m.val • y + a.val + y
      rw [succ_nsmul,add_right_comm]
    · rw [show l = Fin.last d from Fin.ext (by change l.val = d; omega),Strip.seam_step]
      change (0 : ℕ) • y + (a.val + dirIndex x • y) = d • y + a.val + y
      change dirIndex x = d+1 at period
      rw [zero_smul,zero_add,period,succ_nsmul]
      abel
  have hn : 2 ≤ Fintype.card A :=
    (show 2 ≤ addOrderOf x from le_trans (by decide : 2 ≤ 3)
      (ordinary_order (L.dirs_not_two_torsion i))).trans
      (Nat.le_of_dvd Fintype.card_pos (addOrderOf_dvd_card))
  unfold HasLabelledKHamiltonDecomp
  refine Strip.transport_stack P φ one hd even _ hn f e ?_ ?_
  · intro z
    refine .inl ⟨rfl,?_⟩
    change f (Strip.exterior φ d z) = f z + L.dirs (perm 0)
    rw [zero]
    exact advance z
  · rintro a ⟨l,h⟩
    refine .inl ⟨rfl,?_⟩
    change l.val • y + (P.step a h).val = l.val • y + h.val + L.dirs (perm a.succ)
    rewrite [hP,add_assoc]
    rfl

/-- The unit-count case needs no primality condition and no simple-factor
input. Repeated copies have their own labels and their own disjoint paths. -/
theorem unit_stack {k : ℕ} (L : LabelledOrdinaryCayley A k) (i j : Fin k)
    (minimal : Minimum L i) (inside : ∀ a, a ≠ j → InCycle (L.dirs i) (L.dirs a))
    (hn : 3 ≤ dirIndex (L.dirs i)) (odd : Odd (dirIndex (L.dirs i)))
    (unit : addOrderOf (dirIndex (L.dirs i) • L.dirs j) = addOrderOf (L.dirs i))
    (hw : 9 * (k - 2) < addOrderOf (L.dirs i)) :
    HasLabelledKHamiltonDecomp A k L := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ s =>
    obtain ⟨n,he⟩ := odd
    exact unit_stack_period L i j minimal inside (d := 2*n)
      (by omega) (by omega) (by omega) unit (Paths.free_paths (by omega))

end Alspach8Reg
