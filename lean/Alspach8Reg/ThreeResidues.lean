module

public import Alspach8Reg.ResiduePaths

@[expose] public section

namespace Alspach8Reg.Strip

open Grid

variable {w r d s : ℕ}

/-- For count three, a single alternating strip already crosses all
residue classes. The remaining strips can use the preserving choices. -/
theorem start_three (hw : 3 ≤ w) (h : Nat.gcd w r = 3)
    (P : Family (Fin w) (s+1)) (first : ∀ j, (P.u 0 j).val = j.val) :
    Complete (rotatePerm hw r) P.u {0} (fun _ => false) := by
  intro f good
  let φ := rotatePerm hw r
  have uncut (x : Fin w) (big : 3 ≤ x.val) : f x = f (φ x) := by
    apply good.2
    intro mem
    obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp mem
    rw [Finset.mem_singleton.mp hi] at hm
    obtain ⟨j,rfl⟩ := in_piece.mp hm
    rw [first] at big
    omega
  have fixed := restore_residue hw h f uncut
  have cap := good.1 0 (by simp)
  change f (P.u 0 0) = f (P.u 0 1) ∧
    f (φ (P.u 0 1)) = f (φ (P.u 0 2)) ∧ f (P.u 0 2) = f (φ (P.u 0 0)) at cap
  change ∀ x, f (φ x) = f x at fixed
  rw [fixed,fixed,fixed] at cap
  apply residue_chain hw h (by decide) f fixed
  intro x y he le
  have all : x.val = 0 ∨ x.val = 1 := by omega
  rcases all with hx | hx
  · have a : x = P.u 0 0 := Fin.ext (hx.trans (first 0).symm)
    have b : y = P.u 0 1 := Fin.ext (by rw [first]; omega)
    rw [a,b]; exact cap.1
  · have a : x = P.u 0 1 := Fin.ext (hx.trans (first 1).symm)
    have b : y = P.u 0 2 := Fin.ext (by rw [first]; omega)
    rw [a,b]; exact cap.2.1

theorem add_strips {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
    {u : I → Fin 3 → X} {φ : Equiv.Perm X} (sep : Separate u) (T : Finset I)
    (S : Finset I) (b : I → Bool) (ready : Complete φ u S b) :
    ∃ v, Complete φ u (T ∪ S) v := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.empty_union]; exact ⟨b,ready⟩
  | @insert i T _ ih =>
    obtain ⟨v,hv⟩ := ih
    have eq : insert i T ∪ S = insert i (T ∪ S) := by
      ext j
      simp only [Finset.mem_union,Finset.mem_insert]
      tauto
    rw [eq]
    by_cases hi : i ∈ T ∪ S
    · rw [Finset.insert_eq_of_mem hi]; exact ⟨v,hv⟩
    obtain ⟨a,ha⟩ := extend sep hv i hi
    exact ⟨setSide v i a,ha⟩

theorem count_three (hw : 3 ≤ w) (room : 3*(s+1) ≤ w) (h : Nat.gcd w r = 3)
    (even : d % 2 = 0) :
    ∃ b, Closing d (rotatePerm hw r) (consecutive room).u b := by
  let P := consecutive room
  have first (j : Fin 3) : (P.u 0 j).val = j.val := Nat.zero_add _
  obtain ⟨b,hb⟩ := add_strips P.sep Finset.univ {0} _ (start_three hw h P first)
  rw [Finset.union_eq_left.mpr (Finset.subset_univ _)] at hb
  refine ⟨b,?_⟩
  intro g atPath away
  exact hb g ⟨fun i _ => by simpa only [boundary,ite_eq_left even] using atPath i,away⟩

theorem common_three {E : Type} [Fintype E] (room : 3*(s+1) ≤ w)
    (hw : 3 ≤ w) (h : Nat.gcd w r = 3) (hd : 0 < d) (even : d % 2 = 0)
    (G : EdgeIdGraph (Grid.Cell (d+1) w) E) (hn : 2 ≤ Fintype.card (Grid.Cell (d+1) w))
    (idx : Fin (s+2) × Grid.Cell (d+1) w ≃ E)
    (rim : ∀ x, G.Uses x (exterior (rotatePerm hw r) d x) (idx (0,x)))
    (rib : ∀ (i : Fin (s+1)) x, G.Uses x (x.1,succH x.2) (idx (i.succ,x))) :
    HasEdgeIdKHamiltonDecomp G (s+2) := by
  let P := consecutive room
  let φ := rotatePerm hw r
  obtain ⟨b,hb⟩ := count_three hw room h even
  exact (P.trades b φ d).tours G hn idx rim rib (P.exterior_one b φ hd hb)
    (fun i => P.fibre_one b i d)

theorem three_residue_double (hw : 6 ≤ w) (odd : (d+1) % 2 = 1) (hd : 1 ≤ d)
    (h : Nat.gcd w r = 3) : Solved (d+1) w r (by omega) (by omega) := by
  let φ := rotatePerm (by omega : 3 ≤ w) r
  let G := graph (by omega : 2 ≤ d+1) (by omega : 3 ≤ w) φ
  let idx := Equiv.prodCongr (Equiv.swap (0 : Fin 3) 2) (Equiv.refl (Grid.Cell (d+1) w))
  refine common_three (s := 1) hw (by omega : 3 ≤ w) h hd (by omega) G ?_ idx ?_ ?_
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact le_trans (by decide : 2 ≤ 2 * 6) (Nat.mul_le_mul (by omega) hw)
  · rintro ⟨j,x⟩
    refine .inl ⟨rfl,Prod.ext rfl ?_⟩
    change gate φ j x = if j.val+1 < d+1 then x else φ x
    unfold gate
    split_ifs <;> first | rfl | omega
  · intro i x
    fin_cases i <;> exact .inl ⟨rfl,rfl⟩

end Alspach8Reg.Strip
