module

public import Alspach8Reg.Quotient

@[expose] public section

namespace Alspach8Reg

variable {A : Type} [AddCommGroup A] [Fintype A] {k : ℕ}

def PairSpans (x y : A) : Prop := ∀ a : A, ∃ n m : ℕ, n • x + m • y = a

omit [Fintype A] in
theorem pair_of_generator {x : A} (hx : Generates x) (y : A) : PairSpans x y := by
  intro a
  obtain ⟨i, rfl⟩ := hx a
  exact ⟨i.val, 0, by simp [orbit]⟩

theorem prime_generator {y : A} (h : Nat.Prime (Fintype.card A)) (hy : y ≠ 0) :
    Generates y := by
  apply (generates_iff_card _).mpr
  rcases (Nat.dvd_prime h).mp (addOrderOf_dvd_card (x := y)) with e | e
  · have g := addOrderOf_nsmul_eq_zero y
    rw [e, one_smul] at g
    exact (hy g).elim
  · exact e

theorem pair_of_prime {x y : A} (hx : Nat.Prime (dirIndex x)) (hy : ¬ InCycle x y) :
    PairSpans x y := by
  obtain ⟨Q, grp, ft, ⟨π⟩⟩ := project x
  let _ : AddCommGroup Q := grp
  let _ : Fintype Q := ft
  have prime : Nat.Prime (Fintype.card Q) := π.card.symm ▸ hx
  have gen := prime_generator prime (show π.map y ≠ 0 from fun h => hy ((π.zero y).mp h))
  intro a
  obtain ⟨i, hi⟩ := gen (π.map a)
  have hz : π.map (a - i.val • y) = 0 := by
    rw [map_sub, map_nsmul]
    exact sub_eq_zero.mpr hi.symm
  obtain ⟨n, hn⟩ := (π.zero _).mp hz
  exact ⟨n, i.val, by rw [hn, sub_add_cancel]⟩

omit [Fintype A] in
theorem pair_connected {d : Fin k → A} (i j : Fin k) (h : PairSpans (d i) (d j)) :
    ∀ x y, OrdinaryReach d x y := by
  have steps (u : A) (a : Fin k) (n : ℕ) : OrdinaryReach d u (u + n • d a) := by
    induction n with
    | zero => rw [zero_smul, add_zero]
    | succ n ih => exact .tail ih ⟨a, .inl (by rw [succ_nsmul, add_assoc])⟩
  intro x y
  obtain ⟨n, m, eq⟩ := h (y - x)
  have r := (steps x i n).trans (steps (x + n • d i) j m)
  rw [add_assoc, eq, add_comm x, sub_add_cancel] at r
  exact r

theorem outside_exists (L : LabelledOrdinaryCayley A k) (i : Fin k)
    (hi : ¬ Generates (L.dirs i)) : ∃ j, ¬ InCycle (L.dirs i) (L.dirs j) := by
  by_contra! all
  apply hi
  apply generates_of_multiples
  intro a
  have r := L.connected 0 a
  change a ∈ cyclicSubgroup (L.dirs i)
  induction r with
  | refl => exact (cyclicSubgroup _).zero_mem
  | tail _ h ih =>
    obtain ⟨j, hj⟩ := h
    have hm : L.dirs j ∈ cyclicSubgroup (L.dirs i) := all j
    rcases hj with g | g
    · rw [← g]; exact (cyclicSubgroup _).add_mem ih hm
    · have := (cyclicSubgroup (L.dirs i)).sub_mem ih hm
      rw [← g, add_sub_cancel_right] at this
      exact this

def TwoPairs (L : LabelledOrdinaryCayley A k) : Prop :=
  ∃ i j u v : Fin k, i ≠ j ∧ u ≠ v ∧ u ≠ i ∧ u ≠ j ∧ v ≠ i ∧ v ≠ j ∧
    PairSpans (L.dirs i) (L.dirs j) ∧ PairSpans (L.dirs u) (L.dirs v)

def OneOutside (L : LabelledOrdinaryCayley A k) (i : Fin k) : Prop :=
  ∃ j, ¬ InCycle (L.dirs i) (L.dirs j) ∧
    ∀ a, a ≠ j → InCycle (L.dirs i) (L.dirs a)

theorem two_spare (hk : 4 ≤ k) (i j : Fin k) (hne : i ≠ j) :
    ∃ u v : Fin k, u ≠ v ∧ u ≠ i ∧ u ≠ j ∧ v ≠ i ∧ v ≠ j := by
  let s := (Finset.univ.erase i).erase j
  have size : s.card = k - 2 := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hu]; omega : 0 < (s.erase u).card)
  simp only [s, Finset.mem_erase] at hu hv
  exact ⟨u, v, hv.1.symm, hu.2.1, hu.1, hv.2.2.1, hv.2.1⟩

theorem prime_alternatives (hk : 4 ≤ k) (L : LabelledOrdinaryCayley A k)
    (prime : ∀ i, ¬ Generates (L.dirs i) → Nat.Prime (dirIndex (L.dirs i))) :
    (∀ i, Generates (L.dirs i)) ∨ TwoPairs L ∨
      ∃ i, Nat.Prime (dirIndex (L.dirs i)) ∧ OneOutside L i := by
  by_cases all : ∀ i, Generates (L.dirs i)
  · exact .inl all
  right
  obtain ⟨i, hi⟩ := not_forall.mp all
  obtain ⟨j, hj⟩ := outside_exists L i hi
  have ij : i ≠ j := by rintro rfl; exact hj (InCycle.refl _)
  have pair := pair_of_prime (prime i hi) hj
  obtain ⟨u, v, uv, ui, uj, vi, vj⟩ := two_spare hk i j ij
  by_cases gen : Generates (L.dirs u)
  · exact .inl ⟨i, j, u, v, ij, uv, ui, uj, vi, vj, pair, pair_of_generator gen _⟩
  have pu := prime u gen
  by_cases h : ∃ w, w ≠ i ∧ w ≠ j ∧ ¬ InCycle (L.dirs u) (L.dirs w)
  · obtain ⟨w, wi, wj, wo⟩ := h
    have uw : u ≠ w := by rintro rfl; exact wo (InCycle.refl _)
    exact .inl ⟨i, j, u, w, ij, uw, ui, uj, wi, wj, pair, pair_of_prime pu wo⟩
  push Not at h
  by_cases a : InCycle (L.dirs u) (L.dirs i)
  · obtain ⟨w, hw⟩ := outside_exists L u gen
    have wi : w ≠ i := by rintro rfl; exact hw a
    have wj : w = j := Classical.byContradiction fun g => hw (h w wi g)
    subst w
    exact .inr ⟨u, pu, j, hw, fun z hz => if g : z = i then g.symm ▸ a else h z g hz⟩
  by_cases b : InCycle (L.dirs u) (L.dirs j)
  · exact .inr ⟨u, pu, i, a, fun z hz => if g : z = j then g.symm ▸ b else h z hz g⟩
  have hv := h v vi vj
  have pv : Nat.Prime (dirIndex (L.dirs v)) := by
    apply prime v
    intro g
    have hd := hv.index_dvd
    rw [(index_one _).mpr g] at hd
    exact pu.ne_one (Nat.eq_one_of_dvd_one hd)
  have out : ¬ InCycle (L.dirs v) (L.dirs j) := fun g => b (hv.trans g)
  exact .inl ⟨u, i, v, j, ui, vj, uv.symm, vi, uj.symm, ij.symm,
    pair_of_prime pu a, pair_of_prime pv out⟩

end Alspach8Reg

namespace Alspach8Reg

variable {k : ℕ}

theorem pair_partition (hk : 2 ≤ k) (i j : Fin k) (hne : i ≠ j) :
    ∃ e : (Fin 2 ⊕ Fin (k - 2)) ≃ Fin k, e (.inl 0) = i ∧ e (.inl 1) = j := by
  let a := (colourSplit 2 (k - 2)).symm.trans (finCongr (show 2 + (k - 2) = k by omega))
  let b := a.trans (Equiv.swap (a (.inl 0)) i)
  have h : b (.inl 0) = i := Equiv.swap_apply_left _ _
  have he : i ≠ b (.inl 1) := by
    rw [← h]
    exact b.injective.ne (by simp)
  refine ⟨b.trans (Equiv.swap (b (.inl 1)) j), ?_, Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply, h]
  exact Equiv.swap_apply_of_ne_of_ne he hne

theorem right_label (i j : Fin k) (e : (Fin 2 ⊕ Fin (k - 2)) ≃ Fin k)
    (hi : e (.inl 0) = i) (hj : e (.inl 1) = j)
    {x : Fin k} (xi : x ≠ i) (xj : x ≠ j) : ∃ z, e (.inr z) = x := by
  obtain ⟨y, hy⟩ := e.surjective x
  cases y with
  | inl y =>
    fin_cases y
    · exact (xi (hy.symm.trans hi)).elim
    · exact (xj (hy.symm.trans hj)).elim
  | inr y => exact ⟨y, hy⟩

variable {A : Type} [AddCommGroup A] [Fintype A]

theorem solve_two_pairs [DecidableEq A] (bfm : BFM89Hypothesis) (hk : 4 ≤ k)
    (L : LabelledOrdinaryCayley A k) (pairs : TwoPairs L)
    (ih : ∀ R : LabelledOrdinaryCayley A (k - 2), HasLabelledKHamiltonDecomp A (k - 2) R) :
    HasLabelledKHamiltonDecomp A k L := by
  obtain ⟨i, j, u, v, ij, _, ui, uj, vi, vj, h₁, h₂⟩ := pairs
  obtain ⟨e, hi, hj⟩ := pair_partition (by omega) i j ij
  obtain ⟨a, ha⟩ := right_label i j e hi hj ui uj
  obtain ⟨b, hb⟩ := right_label i j e hi hj vi vj
  let P : LabelledOrdinaryCayley A 2 :=
    { dirs := fun z => L.dirs (e (.inl z))
      dirs_not_two_torsion := fun _ => L.dirs_not_two_torsion _
      connected := pair_connected 0 1 (by rw [hi, hj]; exact h₁) }
  let R : LabelledOrdinaryCayley A (k - 2) :=
    { dirs := fun z => L.dirs (e (.inr z))
      dirs_not_two_torsion := fun _ => L.dirs_not_two_torsion _
      connected := pair_connected a b (by rw [ha, hb]; exact h₂) }
  exact combine_labelled L P R e (fun _ => rfl) (fun _ => rfl)
    (quartic_ordinary bfm P) (ih R)

def Minimum (L : LabelledOrdinaryCayley A k) (i : Fin k) : Prop :=
  ∀ j, InCycle (L.dirs i) (L.dirs j) → InCycle (L.dirs j) (L.dirs i)

theorem minimum_of_prime_indices (L : LabelledOrdinaryCayley A k)
    (all : ∀ j, ¬ Generates (L.dirs j) → Nat.Prime (dirIndex (L.dirs j)))
    (i : Fin k) (hi : Nat.Prime (dirIndex (L.dirs i))) : Minimum L i := by
  intro j hj
  have ng : ¬ Generates (L.dirs j) := by
    intro g
    have hd := hj.index_dvd
    rw [(index_one _).mpr g] at hd
    exact hi.ne_one (Nat.eq_one_of_dvd_one hd)
  exact hj.reverse (((Nat.dvd_prime (all j ng)).mp hj.index_dvd).resolve_left hi.ne_one)

def Composite (n : ℕ) : Prop := 1 < n ∧ ¬ Nat.Prime n

theorem minimum_composite (L : LabelledOrdinaryCayley A k)
    (notPrime : ¬ ∀ i, ¬ Generates (L.dirs i) → Nat.Prime (dirIndex (L.dirs i))) :
    ∃ i, Composite (dirIndex (L.dirs i)) ∧ Minimum L i := by
  classical
  push Not at notPrime
  obtain ⟨u, hu, np⟩ := notPrime
  let f (i) := dirIndex (L.dirs i)
  let s := Finset.univ.filter (fun i => Composite (f i))
  have non : s.Nonempty := by
    have ne : f u ≠ 1 := fun h => hu ((index_one _).mp h)
    have pos : 0 < f u := index_pos _
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact ⟨by omega, np⟩⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s f non
  have comp := (Finset.mem_filter.mp hi).2
  refine ⟨i, comp, ?_⟩
  intro j hj
  have hd : f i ∣ f j := hj.index_dvd
  have le : f i ≤ f j := Nat.le_of_dvd (index_pos _) hd
  have cj : Composite (f j) := by
    refine ⟨lt_of_lt_of_le comp.1 le, ?_⟩
    intro p
    rcases (Nat.dvd_prime p).mp hd with e | e
    · exact (Nat.ne_of_gt comp.1) e
    · exact comp.2 (e.symm ▸ p)
  exact hj.reverse (le_antisymm le (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, cj⟩)))

end Alspach8Reg
