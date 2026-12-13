module

public import Alspach8Reg.UnitFibres
public import Alspach8Reg.MixedCuts

@[expose] public section

namespace Alspach8Reg.Strip

open Grid

variable {w r d s : ℕ}

theorem rotation_indices (hw : 3 ≤ w) (cop : Nat.Coprime w r) :
    Function.Bijective (fun i : Fin w => (⟨(r*i.val)%w,Nat.mod_lt _ (by omega)⟩ : Fin w)) := by
  let t (i : Fin w) : Fin w := ⟨(r*i.val)%w,Nat.mod_lt _ (by omega)⟩
  have inj : Function.Injective t := by
    have le (i j : Fin w) (eq : t i = t j) : j.val ≤ i.val := by
      by_contra! bad
      have h : (r*i.val)%w = (r*j.val)%w := congrArg Fin.val eq
      have a := Nat.mod_add_div (r*i.val) w
      have b := Nat.mod_add_div (r*j.val) w
      rw [h] at a
      have dvd : w ∣ r * (j.val-i.val) := by
        rw [Nat.mul_sub,← b,← a,Nat.add_sub_add_left]
        exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
      have := Nat.le_of_dvd (by omega : 0 < j.val-i.val) (cop.dvd_of_dvd_mul_left dvd)
      omega
    exact fun i j h => Fin.ext (le_antisymm (le j i h.symm) (le i j h))
  exact bijective_of_injection t ⟨inj,rfl⟩

theorem rotation_one (hw : 3 ≤ w) (cop : Nat.Coprime w r) :
    SingleOrbit (rotatePerm hw r) := by
  let t (i : Fin w) : Fin w := ⟨(r*i.val)%w,Nat.mod_lt _ (by omega)⟩
  have onto : Function.Surjective t := (rotation_indices hw cop).2
  intro f hf x y
  let z : Fin w := ⟨0,by omega⟩
  have along (n : ℕ) (hn : n < w) : f (t ⟨n,hn⟩) = f (t z) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let i : Fin w := ⟨n,by omega⟩
      have eq : t ⟨n+1,hn⟩ = rotatePerm hw r (t i) := by
        apply Fin.ext
        change (r*(n+1))%w = ((r*n)%w + r)%w
        rw [Nat.mul_succ,Nat.mod_add_mod]
      rw [eq,hf]
      exact ih i.isLt
  obtain ⟨i,rfl⟩ := onto x
  obtain ⟨j,rfl⟩ := onto y
  exact (along i.val i.isLt).trans (along j.val j.isLt).symm

theorem circle_one (w : ℕ) : SingleOrbit (circle w) := by
  intro f hf x y
  obtain ⟨n,rfl⟩ := circle_cyclic x y
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',hf]; exact ih

/-- Reserve successive disjoint triples in the common cyclic order. -/
def consecutive (room : 3*s ≤ w) : Family (Fin w) s where
  u i a := ⟨3*i.val+a.val,by omega⟩
  sep := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    have h : 3*i.val+a.val = 3*j.val+b.val := congrArg Fin.val eq
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  step _ := circle w
  first := by
    intro i
    apply Fin.ext
    change (3*i.val+0+1)%w = 3*i.val+1
    rw [Nat.mod_eq_of_lt (by omega : 3*i.val+0+1 < w)]
  second := by
    intro i
    apply Fin.ext
    change (3*i.val+1+1)%w = 3*i.val+2
    rw [Nat.mod_eq_of_lt (by omega : 3*i.val+1+1 < w)]
  tour _ := circle_one _

theorem common_order {E : Type} [Fintype E] (room : 3*s ≤ w)
    (φ : Equiv.Perm (Fin w)) (one : SingleOrbit φ) (hd : 0 < d)
    (period : d % 2 = 0 ∨ s = 1)
    (G : EdgeIdGraph (Grid.Cell (d+1) w) E) (hn : 2 ≤ Fintype.card (Grid.Cell (d+1) w))
    (idx : Fin (s+1) × Grid.Cell (d+1) w ≃ E)
    (rim : ∀ x, G.Uses x (exterior φ d x) (idx (0,x)))
    (rib : ∀ (i : Fin s) x, G.Uses x (x.1,succH x.2) (idx (i.succ,x))) :
    HasEdgeIdKHamiltonDecomp G (s+1) := by
  by_cases h : d % 2 = 0
  · exact (consecutive room).decompose φ one hd h G hn idx rim rib
  have eq := period.resolve_left h
  subst s
  let P := consecutive room
  let b := fun _ : Fin 1 => false
  exact (P.trades b φ d).tours G hn idx rim rib
    (P.exterior_one b φ hd (close_odd h P.sep one)) (fun i => P.fibre_one b i d)

theorem odd_double (hw : 6 ≤ w) (odd : (d+1) % 2 = 1) (hd : 1 ≤ d)
    (cop : Nat.Coprime w r) : Solved (d+1) w r (by omega) (by omega) := by
  let φ := rotatePerm (by omega : 3 ≤ w) r
  let g := graph (by omega : 2 ≤ d+1) (by omega : 3 ≤ w) φ
  let idx := Equiv.prodCongr (Equiv.swap (0 : Fin 3) 2) (Equiv.refl (Grid.Cell (d+1) w))
  refine common_order (s := 2) hw φ (rotation_one _ cop) hd (.inl (by omega)) g ?_ idx ?_ ?_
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
