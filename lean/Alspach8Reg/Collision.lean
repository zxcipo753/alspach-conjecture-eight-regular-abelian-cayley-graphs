module

public import Alspach8Reg.QuarticQuotients

@[expose] public section

namespace Alspach8Reg

variable {A : Type} [AddCommGroup A] [Fintype A] {k : ℕ}

theorem peel_generator (L : LabelledOrdinaryCayley A (k + 1)) (i : Fin (k + 1))
    (hi : Generates (L.dirs i)) (e : Fin 1 ⊕ Fin k ≃ Fin (k + 1))
    (he : e (.inl 0) = i)
    (conn : ∀ x y, OrdinaryReach (fun j => L.dirs (e (.inr j))) x y)
    (solve : ∀ Q : LabelledOrdinaryCayley A k,
      (∀ j, Q.dirs j = L.dirs (e (.inr j))) → HasLabelledKHamiltonDecomp A k Q) :
    HasLabelledKHamiltonDecomp A (k + 1) L := by
  let P : LabelledOrdinaryCayley A 1 :=
    ⟨fun _ => L.dirs i, fun _ => L.dirs_not_two_torsion i,
      connected_of_generator (d := fun _ : Fin 1 => L.dirs i) 0 hi⟩
  let Q : LabelledOrdinaryCayley A k :=
    ⟨fun j => L.dirs (e (.inr j)), fun _ => L.dirs_not_two_torsion _, conn⟩
  refine combine_labelled L P Q e ?_ (fun _ => rfl) (one_direction P) (solve Q (fun _ => rfl))
  intro j
  rewrite [Subsingleton.elim j 0, he]
  rfl

theorem peel_two_generators (L : LabelledOrdinaryCayley A (k + 1))
    (i j : Fin (k + 1)) (hne : i ≠ j) (hi : Generates (L.dirs i)) (hj : Generates (L.dirs j))
    (solve : ∀ Q : LabelledOrdinaryCayley A k, HasLabelledKHamiltonDecomp A k Q) :
    HasLabelledKHamiltonDecomp A (k + 1) L := by
  let a := (colourSplit 1 k).symm.trans (finCongr (Nat.add_comm 1 k))
  let e := a.trans (Equiv.swap (a (.inl 0)) i)
  have he : e (.inl 0) = i := Equiv.swap_apply_left _ _
  refine peel_generator L i hi e he ?_ (fun Q _ => solve Q)
  obtain ⟨b, hb⟩ := e.surjective j
  cases b with
  | inl b =>
    rw [Subsingleton.elim b 0, he] at hb
    exact (hne hb).elim
  | inr b =>
    apply connected_of_generator b
    rw [hb]
    exact hj

theorem no_exception_odd (L : LabelledOrdinaryCayley A 3) (h : Odd (Fintype.card A)) :
    ¬ IsOrderFourParityException A L := by
  rintro ⟨i, _, _, _, _, _, _, hi, _⟩
  have hd : addOrderOf (L.dirs i) ∣ Fintype.card A := addOrderOf_dvd_card
  rw [hi] at hd
  obtain ⟨a, ha⟩ := hd
  obtain ⟨b, hb⟩ := h
  omega

/-- Only collisions of a nongenerating direction and a different unsigned
direction require a layered construction. -/
def ProperDouble (L : LabelledOrdinaryCayley A 3) : Prop :=
  ∃ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
    Coincident (L.dirs i) (L.dirs j) ∧ ¬ Coincident (L.dirs i) (L.dirs l) ∧
    ¬ Generates (L.dirs i)

def ProperDoubleCase (L : LabelledOrdinaryCayley A 3) : Prop :=
  ProperDouble L → ¬ IsOrderFourParityException A L → HasLabelledKHamiltonDecomp A 3 L

theorem classify_three [DecidableEq A] (bfm : BFM89Hypothesis)
    (L : LabelledOrdinaryCayley A 3)
    (simple : ∀ S : SimpleCayley A 6, HasSimpleKHamiltonDecomp (CayleyAdj S.gens) 3)
    (double : ProperDoubleCase L) (ok : ¬ IsOrderFourParityException A L) :
    HasLabelledKHamiltonDecomp A 3 L := by
  by_cases hd : DistinctDirections L.dirs
  · exact distinct_lift L hd (simple (signedCayley L hd))
  unfold DistinctDirections at hd
  push Not at hd
  obtain ⟨i, j, hij, hne⟩ := hd
  by_cases hi : Generates (L.dirs i)
  · have hj : Generates (L.dirs j) := by
      rw [generates_iff_card] at hi ⊢
      rcases hij with h | h
      · rwa [← h]
      · rwa [h, addOrderOf_neg] at hi
    exact peel_two_generators (k := 2) L i j hne hi hj (quartic_ordinary bfm)
  by_cases hall : ∀ l, Coincident (L.dirs i) (L.dirs l)
  · exact (hi (generates_of_coincident L _ (fun l => (hall l).symm))).elim
  push Not at hall
  obtain ⟨l, hl⟩ := hall
  have hil : i ≠ l := by rintro rfl; exact hl (Coincident.refl _)
  have hjl : j ≠ l := by rintro rfl; exact hl hij
  exact double ⟨i, j, l, hne, hil, hjl, hij, hl, hi⟩ ok

theorem odd_collision_quotient [DecidableEq A] (bfm : BFM89Hypothesis) (wlk : WLK09Hypothesis)
    (h : Odd (Fintype.card A)) (L : LabelledOrdinaryCayley A 3) (double : ProperDoubleCase L) :
    HasLabelledKHamiltonDecomp A 3 L :=
  classify_three bfm L (wlk A h) double (no_exception_odd L h)

def ProperDoubleConstruction : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (L : LabelledOrdinaryCayley A 3), ProperDoubleCase L

theorem collision_from_proper_doubles (bfm : BFM89Hypothesis) (wlk : WLK09Hypothesis)
    (pw : PW26SexticHypothesis) (double : ProperDoubleConstruction) :
    SpecGate.collision_quotient := by
  intro A _ _ _ L ok
  apply classify_three bfm L _ (double A L) ok
  rcases Nat.even_or_odd (Fintype.card A) with h | h
  · exact pw A h
  · exact wlk A h

end Alspach8Reg
