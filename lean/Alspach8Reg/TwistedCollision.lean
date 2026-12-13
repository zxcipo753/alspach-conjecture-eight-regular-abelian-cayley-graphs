module

public import Alspach8Reg.Triangles
public import Alspach8Reg.SquareCriterion
public import Alspach8Reg.GridReflection
public import Alspach8Reg.CrossedPairs
public import Alspach8Reg.ResidueTree

@[expose] public section

namespace Alspach8Reg.Grid

/-- Rows in the ordinary (rotation) part of the small tables. -/
def Seed (m w r : ℕ) : Prop :=
  (w = 4 ∧ (m = 2 ∧ (r = 1 ∨ r = 2 ∨ r = 3) ∨
    m = 3 ∧ (r = 1 ∨ r = 3) ∨ m = 4 ∧ (r = 0 ∨ r = 2))) ∨
  (w = 5 ∧ (m = 3 ∧ (r = 0 ∨ r = 1 ∨ r = 2) ∨ m = 5 ∧ r = 0)) ∨
  (m = 2 ∧ (w = 6 ∧ r = 2 ∨ w = 8 ∧ r = 2 ∨ w = 10 ∧ r = 4))

theorem seed_solved {m w r : ℕ} (hm : 2 ≤ m) (hw : 3 ≤ w) (s : Seed m w r) : Solved m w r hm hw := by
  rcases s with ⟨rfl, ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ |
    ⟨rfl, ⟨rfl, h⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rcases h with rfl | rfl | rfl
    exacts [seed_4_2_1, seed_4_2_2, seed_4_2_3]
  · rcases h with rfl | rfl
    exacts [seed_4_3_1, seed_4_3_3]
  · rcases h with rfl | rfl
    exacts [seed_4_4_0, seed_4_4_2]
  · rcases h with rfl | rfl | rfl
    exacts [seed_5_3_0, seed_5_3_1, seed_5_3_2]
  · exact seed_5_5_0
  · exact seed_6_2_2
  · exact seed_8_2_2
  · exact seed_10_2_4

def EvenSeed (w r : ℕ) : Prop :=
  w = 6 ∧ r = 2 ∨ w = 8 ∧ r = 2 ∨ w = 10 ∧ r = 4

theorem even_seed_solved {m w r : ℕ} (hm : 2 ≤ m) (hw : 3 ≤ w) (he : m % 2 = 0)
    (seed : EvenSeed w r) : Solved m w r hm hw := by
  obtain ⟨n,rfl⟩ : ∃ n, m = 2+2*n := ⟨(m-2)/2, by omega⟩
  rcases seed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact grow_6_2_2 n
  · exact grow_8_2_2 n
  · exact grow_10_2_4 n

theorem coprime_double {m w r : ℕ} (hm : 2 ≤ m) (hw : 6 ≤ w) (hr : 2*r ≤ w)
    (cop : Nat.Coprime w r) : Solved m w r hm (by omega) := by
  by_cases odd : m % 2 = 1
  · cases m with
    | zero => omega
    | succ d => exact Strip.odd_double hw odd (by omega) cop
  have mixed : Decorated (by decide : 2 ≤ 2) (by omega : 3 ≤ w) (rotatePerm (by omega) r) 0 := by
    rcases short_chord hw hr cop with ⟨rfl,ow⟩ | ⟨d,pos,room,adj⟩
    · exact Crossed.mixed hw ow
    · obtain ⟨C⟩ := chord_pair hw cop pos room adj
      exact C.mixed hw (Strip.rotation_one _ cop)
  obtain ⟨n,rfl⟩ : ∃ n, m = 2+2*n := ⟨(m-2)/2,by omega⟩
  exact seam_grow (by decide : 2 ≤ 2) (by omega) (rotatePerm (by omega) r)
    (move_cut (by decide) (by omega) r 0 mixed) n

/-- Only periods two through five and twists through half the width
remain after extending the mixed seeds and reflecting the rail. The
coprime twists use disjoint strips, noncrossing chords or crossed pairs.
At odd period the two-run construction covers every odd seam count. -/
def Remaining : Prop :=
  ∀ (m w r : ℕ) (hm : 2 ≤ m) (hw : 6 ≤ w), m ≤ 5 → 2*r ≤ w →
    (m = 2 → r ≠ 0) → ¬ (m % 2 = 0 ∧ EvenSeed w r) →
    ¬ Nat.Coprime w r → (m%2 = 1 → Nat.gcd w r % 2 = 0) → Solved m w r hm (by omega)

theorem from_short (rest : Remaining) {m w r : ℕ} (hm : 2 ≤ m) (hw : 6 ≤ w)
    (hr : r < w) (nz : m = 2 → r ≠ 0) : Solved m w r hm (by omega) := by
  have base (a : ℕ) (lo : 2 ≤ a) (hi : a ≤ 5) (ok : a = 2 → r ≠ 0) :
      Solved a w r lo (by omega) := by
    have half (s : ℕ) (le : 2*s ≤ w) (nonzero : a = 2 → s ≠ 0) :
        Solved a w s lo (by omega) := by
      by_cases seed : a % 2 = 0 ∧ EvenSeed w s
      · exact even_seed_solved lo (by omega) seed.1 seed.2
      by_cases unit : Nat.Coprime w s
      · exact coprime_double lo hw le unit
      by_cases odd : a%2 = 1 ∧ Nat.gcd w s % 2 = 1
      · exact odd_count_double lo hw odd.2 odd.1
      exact rest a w s lo hw hi le nonzero seed unit (by omega)
    by_cases low : 2*r ≤ w
    · exact half r low ok
    have g := reflect_solved lo (by omega : 3 ≤ w) (by omega : w-r < w)
      (half (w-r) (by omega) (by omega))
    rwa [show w - (w-r) = r by omega] at g
  by_cases small : m ≤ 5
  · exact base m hm small nz
  have decomp : (∃ n : ℕ, m = 4 + 2 * n) ∨ ∃ n : ℕ, m = 5 + 2 * n := by
    by_cases even : m % 2 = 0
    · exact .inl ⟨(m - 4) / 2,by omega⟩
    · exact .inr ⟨(m - 5) / 2,by omega⟩
  rcases decomp with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · exact grow_period (by decide : 2 ≤ 4) (by omega : 3 ≤ w) r (.inl (by decide))
      (base 4 (by decide) (by decide) (by omega)) n
  · exact grow_period (by decide : 2 ≤ 5) (by omega : 3 ≤ w) r (.inl (by decide))
      (base 5 (by decide) (by decide) (by omega)) n

theorem width_three {m w : ℕ} (hm : 2 ≤ m) (hw : 3 ≤ w) (r : ℕ) (he : w = 3) :
    Solved m w r hm hw := by
  subst w
  exact triangle hm r

theorem double_by_order {A : Type} [AddCommGroup A] [Fintype A]
    (L : LabelledOrdinaryCayley A 3) (supply : Odd (Fintype.card A) ∨ Remaining) :
    ProperDoubleCase L := by
  classical
  intro proper ok
  obtain ⟨i, j, l, ij, il, jl, same, _, ng⟩ := proper
  let x := L.dirs i
  let y := L.dirs l
  have inside (a : Fin 3) (h : a ≠ l) : InCycle x (L.dirs a) := by
    rcases (show a = i ∨ a = j by omega) with he | he
    · rw [he]; exact .refl _
    · rw [he]; exact .of_coincident same
  have span : PairSpans x y := stack_spans L inside
  obtain ⟨bij, ret⟩ := coordinates span
  obtain ⟨r, hr⟩ := ret.to_orbit
  have hm : 2 ≤ dirIndex x := by
    have ne : dirIndex x ≠ 1 := fun he => ng ((index_one _).mp he)
    have := index_pos x
    omega
  have hw : 3 ≤ addOrderOf x := ordinary_order (L.dirs_not_two_torsion i)
  have nonzero (h : dirIndex x = 2) : r.val ≠ 0 := by
    intro g
    apply L.dirs_not_two_torsion l
    unfold orbit at hr
    rw [g, zero_smul, h, two_nsmul] at hr
    exact hr.symm
  have parity (h : addOrderOf x = 4) (hl : 3 ≤ dirIndex x) :
      dirIndex x % 2 = r.val % 2 := by
    by_contra bad
    exact ok ⟨i, j, l, ij, il, jl, same, h, dirIndex x, r.val, rfl, hl,
      r.isLt.trans_eq h, hr.symm, bad⟩
  have solved : Solved (dirIndex x) (addOrderOf x) r.val hm hw := by
    by_cases small : addOrderOf x = 3
    · exact width_three hm hw _ small
    by_cases fiveOrLess : addOrderOf x ≤ 5
    · exact up_to_five hm (by omega) fiveOrLess r.isLt nonzero parity
    rcases supply with odd | rest
    · have wdiv := addOrderOf_dvd_card (x := x)
      have mdiv : dirIndex x ∣ Fintype.card A :=
        ⟨addOrderOf x,(size_index x).symm.trans (Nat.mul_comm _ _)⟩
      exact odd_count_double hm (by omega)
        (odd_divisor odd (dvd_trans (Nat.gcd_dvd_left _ _) wdiv)) (odd_divisor odd mdiv)
    · exact from_short rest hm (by omega) r.isLt nonzero
  obtain ⟨e, ei, ej, el⟩ := relabel ij il jl
  let d (c : Fin 3) := if c = 2 then y else x
  have agree (c : Fin 3) : Coincident (d c) (L.dirs (e c)) := by
    fin_cases c
    · change Coincident x (L.dirs (e 0))
      rw [ei]; exact .refl _
    · change Coincident x (L.dirs (e 1))
      rw [ej]; exact same
    · change Coincident y (L.dirs (e 2))
      rw [el]; exact .refl _
  exact (lift_iff hm hw L (Equiv.ofBijective _ bij) e d agree
    (advance_coord hm hw r hr.symm)).mp solved

theorem proper_double (rest : Remaining) : ProperDoubleConstruction :=
  fun _ _ _ _ L => double_by_order L (.inr rest)

theorem wrong_parity {m w r : ℕ} (hm : 3 ≤ m) (hw : w = 4) (hr : r < 4)
    (bad : m % 2 ≠ r % 2) : ¬ Solved m w r (by omega) (by omega) := by
  subst w
  exact fun h => bad ((square_iff (by omega : 2 ≤ m) hr (by omega)).mp h hm)

end Alspach8Reg.Grid

namespace Alspach8Reg

theorem collision_quotient_theorem (bfm : BFM89Hypothesis) (wlk : WLK09Hypothesis)
    (pw : PW26SexticHypothesis) (rest : Grid.Remaining) : SpecGate.collision_quotient :=
  collision_from_proper_doubles bfm wlk pw (Grid.proper_double rest)

theorem odd_collision_from_grids (bfm : BFM89Hypothesis) (wlk : WLK09Hypothesis)
    (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (h : Odd (Fintype.card A)) (L : LabelledOrdinaryCayley A 3) :
    HasLabelledKHamiltonDecomp A 3 L :=
  odd_collision_quotient bfm wlk h L (Grid.double_by_order L (.inl h))

theorem order_four_obstruction {A : Type} [AddCommGroup A] [Fintype A]
    (L : LabelledOrdinaryCayley A 3) (exc : IsOrderFourParityException A L) :
    ¬ HasLabelledKHamiltonDecomp A 3 L := by
  obtain ⟨i, j, l, ij, il, jl, same, hw, m, r, hm, hl, hr, ret, bad⟩ := exc
  let x := L.dirs i
  let y := L.dirs l
  change m = dirIndex x at hm
  subst m
  have inside (a : Fin 3) (h : a ≠ l) : InCycle x (L.dirs a) := by
    rcases (show a = i ∨ a = j by omega) with he | he
    · rw [he]; exact .refl _
    · rw [he]; exact .of_coincident same
  have span : PairSpans x y := stack_spans L inside
  have bij := (Grid.coordinates span).1
  obtain ⟨e, ei, ej, el⟩ := Grid.relabel ij il jl
  let d (c : Fin 3) := if c = 2 then y else x
  have agree (c : Fin 3) : Coincident (d c) (L.dirs (e c)) := by
    fin_cases c
    · change Coincident x (L.dirs (e 0))
      rw [ei]; exact .refl _
    · change Coincident x (L.dirs (e 1))
      rw [ej]; exact same
    · change Coincident y (L.dirs (e 2))
      rw [el]; exact .refl _
  change addOrderOf x = 4 at hw
  let a : Fin (addOrderOf x) := ⟨r, by omega⟩
  have step := Grid.advance_coord (x := x) (y := y) (by omega) (by omega) a ret
  intro h
  exact Grid.wrong_parity hl hw hr bad
    ((Grid.lift_iff (by omega) (by omega) L (Equiv.ofBijective _ bij) e d agree step).mpr h)

theorem collision_iff (bfm : BFM89Hypothesis) (wlk : WLK09Hypothesis)
    (pw : PW26SexticHypothesis) (rest : Grid.Remaining)
    (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (L : LabelledOrdinaryCayley A 3) :
    HasLabelledKHamiltonDecomp A 3 L ↔ ¬ IsOrderFourParityException A L :=
  ⟨fun h e => order_four_obstruction L e h, collision_quotient_theorem bfm wlk pw rest A L⟩

end Alspach8Reg
