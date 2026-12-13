module

public import Alspach8Reg.Products

@[expose] public section

namespace Alspach8Reg

abbrev Cube := Fin 4 → ZMod 2

def unitBit (i : Fin 4) : Cube := fun j => if j = i then 1 else 0

theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) x

theorem bit_cancel (x : ZMod 2) : x + x = 0 :=
  (by decide : ∀ b : ZMod 2, b + b = 0) x

theorem cube_walk (x y : Cube) : CayleyReach unitBit x y := by
  classical
  have aux (s : Finset (Fin 4)) :
      CayleyReach unitBit x (fun j => if j ∈ s then y j else x j) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Relation.ReflTransGen.refl : CayleyReach unitBit x x)
    | @insert i s hi ih =>
      by_cases h : x i = y i
      · have he : (fun j => if j ∈ insert i s then y j else x j) =
            (fun j => if j ∈ s then y j else x j) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [h]
          · simp [hj]
        rw [he]
        exact ih
      · refine .tail ih ⟨i, ?_⟩
        funext j
        by_cases hj : j = i
        · subst j
          have hxy : x i + 1 = y i := by
            rcases bit_cases (x i) with hx | hx <;> rcases bit_cases (y i) with hy | hy
            · exact (h (hx.trans hy.symm)).elim
            · rw [hx, hy, zero_add]
            · rw [hx, hy, bit_cancel]
            · exact (h (hx.trans hy.symm)).elim
          simp [unitBit, hi, hxy]
        · simp [unitBit, hj]
  simpa using aux Finset.univ

def fourCube : SimpleCayley Cube 4 where
  gens := unitBit
  gens_ne_zero := by
    intro i h
    have he := congrFun h i
    simp [unitBit] at he
  gens_inj := by
    intro i j he
    by_contra hne
    have hi := congrFun he i
    simp [unitBit, hne] at hi
  gens_neg_closed := by
    intro i
    refine ⟨i, ?_⟩
    exact (eq_neg_iff_add_eq_zero.mpr (show unitBit i + unitBit i = 0 from
      funext fun j => bit_cancel (unitBit i j))).symm
  connected := cube_walk

theorem SimpleCayley.adj_symm {A : Type} [AddCommGroup A] {d : ℕ} (S : SimpleCayley A d)
    (u v : A) (h : CayleyAdj S.gens u v) : CayleyAdj S.gens v u := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, hj⟩ := S.gens_neg_closed i
  exact ⟨j, by rw [← hj, add_neg_cancel_right]⟩

theorem cube_product (bfm : BFM89Hypothesis) (st : Stong91Hypothesis) :
    HasSimpleKHamiltonDecomp (BoxAdj (CayleyAdj unitBit) (CayleyAdj unitBit)) 4 :=
  stong_simple st (bfm Cube fourCube) (bfm Cube fourCube)
    fourCube.adj_symm fourCube.adj_symm (by decide) (by decide) (.inl (by decide))

variable {A : Type} [AddCommGroup A]

def cubeSum (d : Fin 4 → A) (x : Cube) := ∑ i, if x i = 0 then 0 else d i

theorem cubeSum_flip (d : Fin 4 → A) (hd : ∀ i, d i + d i = 0)
    (x : Cube) (i : Fin 4) : cubeSum d (x + unitBit i) = cubeSum d x + d i := by
  have h : i ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ _
  unfold cubeSum
  rw [← Finset.add_sum_erase _ _ h, ← Finset.add_sum_erase _ (fun j =>
    if x j = 0 then 0 else d j) h, add_right_comm _ _ (d i)]
  congr 1
  · rcases bit_cases (x i) with hi | hi
    · simp [unitBit, hi]
    · simp [unitBit, hi, bit_cancel, hd]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [unitBit, (Finset.mem_erase.mp hj).1]

theorem rank_eight [Fintype A] (bfm : BFM89Hypothesis) (st : Stong91Hypothesis)
    (S : EightRegCayley A) (inv : ∀ i, S.gens i + S.gens i = 0)
    (hn : Fintype.card A = 256) : HasFourHamiltonDecomp A S := by
  let e : (Fin 4 ⊕ Fin 4) ≃ Fin 8 := (colourSplit 4 4).symm
  let p (i : Fin 4) := S.gens (e (.inl i))
  let q (i : Fin 4) := S.gens (e (.inr i))
  let f (z : Cube × Cube) := cubeSum p z.1 + cubeSum q z.2
  have hp (x y i) : f (x + unitBit i, y) = f (x, y) + p i := by
    change cubeSum p (x + unitBit i) + cubeSum q y = cubeSum p x + cubeSum q y + p i
    rw [cubeSum_flip p (fun _ => inv _), add_right_comm]
  have hq (x y i) : f (x, y + unitBit i) = f (x, y) + q i := by
    change cubeSum p x + cubeSum q (y + unitBit i) = cubeSum p x + cubeSum q y + q i
    rw [cubeSum_flip q (fun _ => inv _), add_assoc]
  have onto : Function.Surjective f := by
    intro a
    have r := S.connected (f (0, 0)) a
    induction r with
    | refl => exact ⟨(0, 0), rfl⟩
    | tail _ h ih =>
      obtain ⟨⟨x, y⟩, hxy⟩ := ih
      obtain ⟨i, hi⟩ := h
      obtain ⟨j, rfl⟩ := e.surjective i
      cases j with
      | inl j => exact ⟨(x + unitBit j, y), by rw [hp, hxy]; exact hi⟩
      | inr j => exact ⟨(x, y + unitBit j), by rw [hq, hxy]; exact hi⟩
  have card : Fintype.card (Cube × Cube) = Fintype.card A := by
    simp [Cube, ZMod.card, hn]
  have bij := bijective_of_surjection f ⟨onto, card⟩
  refine (cube_product bfm st).transport (Equiv.ofBijective f bij) ?_
  rintro ⟨x, y⟩ ⟨u, v⟩
  change ((CayleyAdj unitBit x u ∧ y = v) ∨ (x = u ∧ CayleyAdj unitBit y v)) ↔
    CayleyAdj S.gens (f (x, y)) (f (u, v))
  constructor
  · rintro (⟨⟨i, rfl⟩, rfl⟩ | ⟨rfl, ⟨i, rfl⟩⟩)
    · exact ⟨e (.inl i), (hp x y i).symm⟩
    · exact ⟨e (.inr i), (hq x y i).symm⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j with
    | inl j =>
      obtain ⟨ha, hb⟩ := Prod.mk.inj (bij.1 ((hp x y j).trans hi))
      exact .inl ⟨⟨j, ha⟩, hb⟩
    | inr j =>
      obtain ⟨ha, hb⟩ := Prod.mk.inj (bij.1 ((hq x y j).trans hi))
      exact .inr ⟨ha, j, hb⟩

end Alspach8Reg
