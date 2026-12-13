module

public import Alspach8Reg.Insertion

@[expose] public section

namespace Alspach8Reg.Pools

variable {X : Type} [DecidableEq X]

abbrev Pool (X : Type) := Finset (Finset X)

def Packed (S : Pool X) : Prop :=
  (∀ t ∈ S, t.card = 3) ∧
    ∀ t ∈ S, ∀ u ∈ S, ∀ x ∈ t, x ∈ u → t = u

def lost (S : Pool X) (B : Finset X) : Pool X := S.filter fun t => ¬ Disjoint t B

theorem lost_le {S : Pool X} (h : Packed S) (B : Finset X) : (lost S B).card ≤ B.card := by
  classical
  have pick (t : Finset X) (ht : t ∈ lost S B) : ∃ x, x ∈ t ∧ x ∈ B :=
    Finset.not_disjoint_iff.mp (Finset.mem_filter.mp ht).2
  choose f hf using pick
  let g (t : ↥(lost S B)) : ↥B := ⟨f t.val t.property, (hf _ t.property).2⟩
  have inj : Function.Injective g := by
    intro t u he
    apply Subtype.ext
    have hx : f t.val t.property = f u.val u.property := congrArg Subtype.val he
    exact h.2 _ (Finset.mem_filter.mp t.property).1 _ (Finset.mem_filter.mp u.property).1
      _ (hf _ t.property).1 (hx.symm ▸ (hf _ u.property).1)
  simpa using Fintype.card_le_of_injective g inj

theorem trim {S : Pool X} (h : Packed S) (B : Finset X) {p : ℕ}
    (room : B.card + p ≤ S.card) :
    ∃ R : Pool X, R ⊆ S ∧ R.card = p ∧ ∀ t ∈ R, Disjoint t B := by
  have sub : lost S B ⊆ S := Finset.filter_subset _ _
  have ok : p ≤ (S \ lost S B).card := by
    rw [Finset.card_sdiff_of_subset sub]
    have := lost_le h B
    omega
  obtain ⟨R, hr, hc⟩ := Finset.exists_subset_card_eq ok
  refine ⟨R, fun t ht => (Finset.mem_sdiff.mp (hr ht)).1, hc, ?_⟩
  intro t ht
  obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp (hr ht)
  exact Classical.byContradiction fun g => hn (Finset.mem_filter.mpr ⟨hm, g⟩)

def support (R : Pool X) : Finset X := R.biUnion id

theorem support_size {R S : Pool X} (h : Packed S) (hr : R ⊆ S) :
    (support R).card ≤ 3 * R.card := by
  calc
    _ ≤ ∑ t ∈ R, t.card := Finset.card_biUnion_le
    _ = ∑ _t ∈ R, 3 := Finset.sum_congr rfl (fun t ht => h.1 t (hr ht))
    _ = 3 * R.card := by simp [Nat.mul_comm]

theorem separated {R : Pool X} {B : Finset X} (h : ∀ t ∈ R, Disjoint t B) :
    Disjoint (support R) B := by
  rw [Finset.disjoint_left]
  intro x hx hb
  obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
  exact Finset.disjoint_left.mp (h t ht) hxt hb

/-- Greedy reservation. The budget is charged for previously placed colours
and for the initial root columns only. -/
theorem reserve {I : Type} [DecidableEq I] (pool : I → Pool X)
    (packed : ∀ i, Packed (pool i)) (B : Finset X) (p : ℕ) (s : Finset I)
    (room : ∀ i ∈ s, B.card + 3 * p * (s.card - 1) + p ≤ (pool i).card) :
    ∃ R : I → Pool X,
      (∀ i ∈ s, R i ⊆ pool i ∧ (R i).card = p ∧ Disjoint (support (R i)) B) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (support (R i)) (support (R j))) ∧
      (s.biUnion fun i => support (R i)).card ≤ 3 * p * s.card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | @insert a s ha ih =>
    have eq := Finset.card_insert_of_notMem ha
    obtain ⟨R, hr, dis, size⟩ := ih (by
      intro i hi
      have h := room i (Finset.mem_insert_of_mem hi)
      rw [eq, Nat.add_sub_cancel] at h
      have := Nat.mul_le_mul_left (3 * p) (Nat.sub_le s.card 1)
      omega)
    let U := s.biUnion fun i => support (R i)
    have free : (B ∪ U).card + p ≤ (pool a).card := by
      have h := room a (Finset.mem_insert_self _ _)
      rw [eq, Nat.add_sub_cancel] at h
      have h' := Finset.card_union_le B U
      change U.card ≤ _ at size
      omega
    obtain ⟨P, sub, hc, hp⟩ := trim (packed a) (B ∪ U) free
    have empty := separated hp
    have fresh (i) (hi : i ∈ s) : Disjoint (support P) (support (R i)) := by
      apply Disjoint.mono_right _ empty
      intro x hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)
    let R' (i : I) := if i = a then P else R i
    have old (i) (hi : i ∈ s) : R' i = R i := by
      dsimp only [R']
      simp [show i ≠ a from fun h => ha (h ▸ hi)]
    have new : R' a = P := by simp [R']
    refine ⟨R', ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with hi | hi
      · rw [hi, new]
        exact ⟨sub, hc, empty.mono_right Finset.subset_union_left⟩
      · rw [old i hi]; exact hr i hi
    · intro i hi j hj hne
      rcases Finset.mem_insert.mp hi with hi | hi <;>
        rcases Finset.mem_insert.mp hj with hj | hj
      · exact (hne (hi.trans hj.symm)).elim
      · rw [hi, new, old j hj]; exact fresh j hj
      · rw [hj, new, old i hi]; exact (fresh i hi).symm
      · rw [old i hi, old j hj]; exact dis i hi j hj hne
    · have he : (s.biUnion fun i => support (R' i)) = U := by
        ext x
        simp only [U, Finset.mem_biUnion]
        exact ⟨fun ⟨i, hi, g⟩ => ⟨i, hi, by rwa [old i hi] at g⟩,
          fun ⟨i, hi, g⟩ => ⟨i, hi, by rwa [old i hi]⟩⟩
      rw [biUnion_add, new, he, eq, Nat.mul_succ]
      have hs := support_size (packed a) sub
      rw [hc] at hs
      have hu := Finset.card_union_le (support P) U
      change U.card ≤ _ at size
      omega

/-- The three points of block j are successive entries of the base order. -/
def triple {N : ℕ} (o : Equiv.Perm (Fin N)) (j : Fin (N / 3)) : Finset (Fin N) :=
  {o ⟨3 * j.val, by omega⟩, o ⟨3 * j.val + 1, by omega⟩, o ⟨3 * j.val + 2, by omega⟩}

theorem triple_unique {N : ℕ} (o : Equiv.Perm (Fin N)) {i j : Fin (N / 3)}
    {x : Fin N} (hi : x ∈ triple o i) (hj : x ∈ triple o j) : i = j := by
  simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
    (have hval := congrArg Fin.val (o.injective (hi.symm.trans hj))
     dsimp only at hval
     exact Fin.ext (by omega))

theorem triple_pool {N : ℕ} (o : Equiv.Perm (Fin N)) :
    Packed (Finset.univ.image (triple o)) ∧
    (Finset.univ.image (triple o)).card = N / 3 := by
  have size (i : Fin (N / 3)) : (triple o i).card = 3 := by
    unfold triple
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [Fin.ext_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact size i
  · intro t ht u hu x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact congrArg (triple o) (triple_unique o hx hy)
  · have inj : Function.Injective (triple o) := by
      intro i j h
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [size]; omega : 0 < (triple o i).card)
      exact triple_unique o hx (h ▸ hx)
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

end Alspach8Reg.Pools

namespace Alspach8Reg.Pools

variable {X : Type} [DecidableEq X]

theorem expectation {S T : Pool X} (hs : Packed S) (ht : Packed T)
    {K P : ℕ} (cs : S.card = K) (ct : T.card = K)
    (strict : K * Nat.choose (K - 3) P > (P - 1) * Nat.choose K P) :
    ∃ R U : Pool X, R ⊆ S ∧ U ⊆ T ∧ R.card = P ∧ U.card = P ∧
      Disjoint (support R) (support U) := by
  classical
  have enough (t : Finset X) (h : t ∈ T) : ∃ W : Pool X, W ⊆ S ∧ W.card = K - 3 ∧
      ∀ u ∈ W, Disjoint u t := by
    have ok : K - 3 ≤ (S \ lost S t).card := by
      have l := lost_le hs t
      rw [ht.1 _ h] at l
      rw [Finset.card_sdiff_of_subset (show lost S t ⊆ S from Finset.filter_subset _ _), cs]
      omega
    obtain ⟨W, hw, size⟩ := Finset.exists_subset_card_eq ok
    refine ⟨W, fun u hu => (Finset.mem_sdiff.mp (hw hu)).1, size, ?_⟩
    intro u hu
    obtain ⟨hu', hn⟩ := Finset.mem_sdiff.mp (hw hu)
    exact Classical.byContradiction fun g => hn (Finset.mem_filter.mpr ⟨hu', g⟩)
  let choices := S.powersetCard P
  let good (R : Pool X) := T.filter fun t => Disjoint (support R) t
  let weight (R : Pool X) (t : Finset X) : ℕ := if Disjoint (support R) t then 1 else 0
  have column (t) (h : t ∈ T) : Nat.choose (K - 3) P ≤ ∑ R ∈ choices, weight R t := by
    obtain ⟨W, hw, size, ok⟩ := enough t h
    have sub : W.powersetCard P ⊆ choices.filter (fun R => Disjoint (support R) t) := by
      intro R hR
      obtain ⟨hr, hc⟩ := Finset.mem_powersetCard.mp hR
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hr.trans hw, hc⟩,
        separated (fun u hu => ok u (hr hu))⟩
    have l := Finset.card_le_card sub
    rw [Finset.card_powersetCard, size] at l
    simpa only [weight, Finset.sum_boole, Nat.cast_id] using l
  have row (R) : ∑ t ∈ T, weight R t = (good R).card := by
    simp only [weight, good, Finset.sum_boole, Nat.cast_id]
  have big : ∃ R ∈ choices, P ≤ (good R).card := by
    by_contra! small
    have upper (R) (h : R ∈ choices) : ∑ t ∈ T, weight R t ≤ P - 1 := by
      rw [row]
      have := small R h
      omega
    have bound : (∑ _t ∈ T, Nat.choose (K - 3) P) ≤ ∑ _R ∈ choices, (P - 1) := by
      apply le_trans (Finset.sum_le_sum column)
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum upper
    rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, ct] at bound
    have hc : choices.card = Nat.choose K P := by
      unfold choices
      rw [Finset.card_powersetCard, cs]
    rw [hc, Nat.mul_comm _ (P - 1)] at bound
    exact (not_le.mpr strict) bound
  obtain ⟨R, hr, count⟩ := big
  obtain ⟨U, hu, hc⟩ := Finset.exists_subset_card_eq count
  obtain ⟨sub, card⟩ := Finset.mem_powersetCard.mp hr
  exact ⟨R, U, sub, fun t h => (Finset.mem_filter.mp (hu h)).1, card, hc,
    (separated (fun t h => (Finset.mem_filter.mp (hu h)).2.symm)).symm⟩

theorem sharp_counts :
    12 * Nat.choose (12 - 3) 4 > (4 - 1) * Nat.choose 12 4 ∧
    19 * Nat.choose (19 - 3) 6 > (6 - 1) * Nat.choose 19 6 ∧
    22 * Nat.choose (22 - 3) 7 > (7 - 1) * Nat.choose 22 7 := by
  norm_num [Nat.choose]

theorem phase {w L : ℕ} (hw : 3 * (L + 1) < w) (A B C : Finset (Fin w))
    (a : A.card ≤ L + 1) (b : B.card ≤ L + 1) (c : C.card ≤ L + 1) :
    ∃ x, x ∉ A ∧ x ∉ B ∧ x ∉ C := by
  have h : (A ∪ B ∪ C).card < (Finset.univ : Finset (Fin w)).card := by
    have := Finset.card_union_le A B
    have := Finset.card_union_le (A ∪ B) C
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨x, _, he⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_union, not_or] at he
  exact ⟨x, he.1.1, he.1.2, he.2⟩

end Alspach8Reg.Pools
