module

public import Alspach8Reg.Exchange
public import Alspach8Reg.Walecki

@[expose] public section

namespace Alspach8Reg

variable {A : Type} [AddCommGroup A] [Fintype A]

omit [Fintype A] in
theorem exponent_two (S : EightRegCayley A) (inv : ∀ i, S.gens i + S.gens i = 0)
    (x : A) : x + x = 0 := by
  have r := S.connected 0 x
  induction r with
  | refl => exact zero_add _
  | tail _ h ih =>
    obtain ⟨i, rfl⟩ := h
    rw [add_add_add_comm, ih, inv, zero_add]

omit [Fintype A] in
theorem reaches_of_spans {d : ℕ} (g : Fin d → A) (inv : ∀ x : A, x + x = 0)
    (span : ∀ H : AddSubgroup A, (∀ i, g i ∈ H) → ∀ x, x ∈ H) :
    ∀ x y, CayleyReach g x y := by
  have move (u : A) {x y : A} (r : CayleyReach g x y) : CayleyReach g (u + x) (u + y) := by
    induction r with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨i, rfl⟩ := h
      exact .tail ih ⟨i, add_assoc _ _ _⟩
  let H : AddSubgroup A :=
    { carrier := {x | CayleyReach g 0 x}
      zero_mem' := Relation.ReflTransGen.refl
      add_mem' := by
        intro x y hx hy
        have h := move x (show CayleyReach g 0 y from hy)
        rw [add_zero] at h
        exact Relation.ReflTransGen.trans hx h
      neg_mem' := by
        intro x hx
        rw [← eq_neg_iff_add_eq_zero.mpr (inv x)]
        exact hx }
  have all := span H (fun i => Relation.ReflTransGen.single ⟨i, zero_add _⟩)
  intro x y
  have h := move x (show CayleyReach g 0 (y - x) from all _)
  rw [add_zero, add_comm x, sub_add_cancel] at h
  exact h

namespace Binary

variable [DecidableEq A]

def Step (T : Finset A) (x y : A) : Prop := ∃ a ∈ T, x + a = y

theorem quartic_set (bfm : BFM89Hypothesis) {T : Finset A} (tc : T.card = 4)
    (tn : 0 ∉ T) (ht : Spans T) (inv : ∀ x : A, x + x = 0) :
    HasSimpleKHamiltonDecomp (Step T) 2 := by
  let e := (Fintype.equivFinOfCardEq (by simpa using tc : Fintype.card ↥T = 4)).symm
  let g (i : Fin 4) := (e i).val
  have hg (i) : g i ∈ T := (e i).property
  have onto (a) (ha : a ∈ T) : ∃ i, g i = a := by
    obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  let C : SimpleCayley A 4 :=
    { gens := g
      gens_ne_zero := fun i hi => tn (hi ▸ hg i)
      gens_inj := fun _ _ h => e.injective (Subtype.ext h)
      gens_neg_closed := fun i => ⟨i, (eq_neg_iff_add_eq_zero.mpr (inv (g i))).symm⟩
      connected := reaches_of_spans g inv (by
        intro H h
        apply ht H
        intro a ha
        obtain ⟨i, rfl⟩ := onto a ha
        exact h i) }
  have he : Step T = CayleyAdj C.gens := by
    funext x y
    apply propext
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, rfl⟩ := onto a ha
      exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩
      exact ⟨g i, hg i, hi⟩
  rw [he]
  exact bfm A C

theorem split_tours (bfm : BFM89Hypothesis) {S : Finset A}
    (inv : ∀ x : A, x + x = 0) (size : S.card = 8) (nz : 0 ∉ S) (h : Split S) :
    HasSimpleKHamiltonDecomp (Step S) 4 := by
  obtain ⟨T, B, tc, bc, rfl, ht, hb⟩ := h
  have dis : Disjoint T B := Finset.card_union_eq_card_add_card.mp (by omega)
  refine combine_simple (quartic_set bfm tc (fun h => nz (Finset.mem_union_left _ h)) ht inv)
    (quartic_set bfm bc (fun h => nz (Finset.mem_union_right _ h)) hb inv) ?_ ?_
  · intro x y
    simp only [Step, Finset.mem_union]
    grind
  · rintro x y u v ⟨a, ha, rfl⟩ ⟨b, hb', rfl⟩ h
    have eq : a = b := by
      rcases h with ⟨rfl, h⟩ | ⟨h, g⟩
      · exact add_left_cancel h
      · rw [h, add_assoc] at g
        have hba : b + a = 0 := add_left_cancel (g.trans (add_zero u).symm)
        exact add_left_cancel (hba.trans (inv b).symm)
    exact Finset.disjoint_left.mp dis (eq ▸ ha) hb'

theorem punctured_tours {S : Finset A} (n : Fintype.card A = 16) (inv : ∀ x : A, x + x = 0)
    (size : S.card = 8) (nz : 0 ∉ S) (h : Punctured S) :
    HasSimpleKHamiltonDecomp (Step S) 4 := by
  obtain ⟨H, a, ha, out, hi⟩ := h
  let T := insert 0 (S.erase a)
  have tc : T.card = 8 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (fun h => nz (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem ha, size]
  have th : In T H := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact H.zero_mem
    · exact hi x hx
  have full (x : A) (hx : x ∈ H) : x ∈ T := by
    by_contra h
    have g : In (insert x T) H := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · exact th z hz
    have l := at_most_eight n g ⟨a, out⟩
    rw [Finset.card_insert_of_notMem h, tc] at l
    omega
  let e := (Fintype.equivFinOfCardEq (by simpa using tc : Fintype.card ↥T = 8)).symm
  let p (i : Fin 8) := (e i).val
  have pi : Function.Injective p := fun _ _ h => e.injective (Subtype.ext h)
  have ph (i) : p i ∈ H := th _ (e i).property
  let f (z : Walecki.Prism) := if z.1 then p z.2 + a else p z.2
  have cross (i j) : p i ≠ p j + a := by
    intro he
    exact out (by simpa using H.sub_mem (he ▸ ph i : p j + a ∈ H) (ph j))
  have inj : Function.Injective f := by
    rintro ⟨b, i⟩ ⟨c, j⟩ h
    cases b <;> cases c
    · exact Prod.ext rfl (pi h)
    · exact (cross i j h).elim
    · exact (cross j i h.symm).elim
    · exact Prod.ext rfl (pi (add_right_cancel h))
  have bij := bijective_of_injection f
    ⟨inj, by simp [Walecki.Prism, n]⟩
  have step (x y) : Step S x y ↔ x + y ∈ S := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← add_assoc, inv, zero_add]
      exact hu
    · intro hxy
      exact ⟨_, hxy, by rw [← add_assoc, inv, zero_add]⟩
  have same (i j) : p i + p j ∈ S ↔ i ≠ j := by
    constructor
    · rintro h rfl
      rw [inv] at h
      exact nz h
    · intro h
      rcases Finset.mem_insert.mp (full _ (H.add_mem (ph i) (ph j))) with he | he
      · exact (h (pi (add_right_cancel (he.trans (inv (p j)).symm)))).elim
      · exact (Finset.mem_erase.mp he).2
  have other (i j) : p i + p j + a ∈ S ↔ i = j := by
    constructor
    · intro h
      by_cases eq : p i + p j + a = a
      · have hz : p i + p j = 0 := add_right_cancel (eq.trans (zero_add a).symm)
        exact pi (add_right_cancel (hz.trans (inv (p j)).symm))
      · have hm := hi _ (Finset.mem_erase.mpr ⟨eq, h⟩)
        exact (out (by simpa using H.sub_mem hm (H.add_mem (ph i) (ph j)))).elim
    · rintro rfl
      rw [inv, zero_add]
      exact ha
  refine Walecki.prism_tours.transport (Equiv.ofBijective f bij) ?_
  rintro ⟨b, i⟩ ⟨c, j⟩
  change Walecki.Adj (b, i) (c, j) ↔ Step S (f (b, i)) (f (c, j))
  rw [step]
  cases b <;> cases c <;> simp only [Walecki.Adj, f, Bool.false_eq_true, ↓reduceIte]
  · simpa using (same i j).symm
  · rw [← add_assoc]; simpa using (other i j).symm
  · rw [add_right_comm]; simpa using (other i j).symm
  · rw [add_add_add_comm, inv, add_zero]; simpa using (same i j).symm

end Binary

theorem rank_four [DecidableEq A] (bfm : BFM89Hypothesis) (S : EightRegCayley A)
    (inv : ∀ i, S.gens i + S.gens i = 0) (hn : Fintype.card A = 16) :
    HasFourHamiltonDecomp A S := by
  let T := Finset.univ.image S.gens
  have size : T.card = 8 := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ S.gens_inj, Finset.card_univ, Fintype.card_fin]
  have nz : 0 ∉ T := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact S.gens_ne_zero i hi
  have span : Binary.Spans T := by
    intro H hi x
    have r := S.connected 0 x
    induction r with
    | refl => exact H.zero_mem
    | tail _ h ih =>
      obtain ⟨i, rfl⟩ := h
      exact H.add_mem ih (hi _ (Finset.mem_image_of_mem S.gens (Finset.mem_univ i)))
  have eq : CayleyAdj S.gens = Binary.Step T := by
    funext x y
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, Finset.mem_image_of_mem S.gens (Finset.mem_univ i), hi⟩
    · rintro ⟨a, ha, h⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨i, h⟩
  unfold HasFourHamiltonDecomp
  rw [eq]
  have all := exponent_two S inv
  rcases Binary.split_or_punctured hn size nz (fun x _ => all x) span with h | h
  · exact Binary.split_tours bfm all size nz h
  · exact Binary.punctured_tours hn all size nz h

def ExtremalRanks : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : EightRegCayley A),
    (∀ i, S.gens i + S.gens i = 0) → (Fintype.card A = 16 ∨ Fintype.card A = 256) →
      HasFourHamiltonDecomp A S

theorem eight_involutions_extremal_ranks (bfm : BFM89Hypothesis) (st : Stong91Hypothesis) :
    ExtremalRanks := by
  intro A _ _ _ S inv h
  exact h.elim (rank_four bfm S inv) (rank_eight bfm st S inv)

end Alspach8Reg
