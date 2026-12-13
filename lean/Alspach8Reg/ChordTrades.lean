module

public import Alspach8Reg.ChordDistance

@[expose] public section

namespace Alspach8Reg.Grid.Chords

variable {w : ℕ} {φ : Equiv.Perm (Fin w)} (C : Chords φ)

def outer : Surgery (Cell 2 w) (Σ _i : Fin 2, Unit) where
  next := Strip.exterior φ 1
  a z := (0,C.a z.1)
  b z := (0,succH (C.a z.1))
  square _ := true
  distinct := by
    rintro ⟨⟨i,⟨⟩⟩,b⟩ ⟨⟨j,⟨⟩⟩,c⟩ eq
    have e : tip C.a (i,b) = tip C.a (j,c) := by
      cases b <;> cases c <;> exact congrArg Prod.snd eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (C.separate e)
    rfl

def inner (i : Fin 2) : Surgery (Cell 2 w) Unit where
  next := Equiv.prodCongr (Equiv.refl _) (circle _)
  a _ := (0,C.a i)
  b _ := (1,C.a i)
  square _ := true
  distinct := by
    rintro ⟨⟨⟩,b⟩ ⟨⟨⟩,c⟩ h
    have eq : (if b then 1 else 0 : Fin 2) = (if c then 1 else 0) := by
      cases b <;> cases c <;> exact congrArg Prod.fst h
    cases b <;> cases c <;> first | rfl | contradiction

def trade : Trades (Cell 2 w) 2 (fun _ => Unit) where
  outer := C.outer
  inner := C.inner
  outside _ := rfl
  inside _ _ := rfl
  corner _ _ := rfl
  along _ _ := rfl
  across _ _ := rfl
  far _ _ := rfl

theorem inner_one (i : Fin 2) : (C.inner i).OneCircuit := by
  refine (square_switch (C.inner i) rfl).1 ?_ ?_
  · intro f fixed linked
    have level (j : Fin 2) (x y : Fin w) : f (j,x) = f (j,y) :=
      Strip.circle_one w (fun z => f (j,z)) (fun z => fixed (j,z)) x y
    have step : f (0,C.a i) = f (1,C.a i) := linked () (Finset.mem_univ _)
    have same (j : Fin 2) (x : Fin w) : f (j,x) = f (0,C.a i) := by
      fin_cases j
      · exact level _ _ _
      · exact (level 1 x _).trans step.symm
    rintro ⟨j,x⟩ ⟨l,y⟩
    exact (same j x).trans (same l y).symm
  · exact ⟨fun p => decide (p.1 = 0),fun _ => rfl,by change true ≠ false; decide⟩

theorem outer_one (one : SingleOrbit φ) : C.outer.OneCircuit := by
  intro f after
  let g (x : Fin w) := f (0,x)
  have seam (x : Fin w) : g (φ x) = f (1,x) := by
    have free : C.outer.Intact (1,x) := by
      rintro ⟨i,⟨⟩⟩
      exact ⟨fun h => (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst h),
        fun h => (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst h)⟩
    have h := after.1 (1,x) free
    change f (Strip.exterior φ 1 (Fin.last 1,x)) = f (1,x) at h
    rwa [Strip.seam_step] at h
  have fixed (x) (h : ∀ i, x ≠ C.a i ∧ x ≠ succH (C.a i)) : g (φ x) = g x := by
    apply (seam x).trans
    have free : C.outer.Intact (0,x) := by
      rintro ⟨i,⟨⟩⟩
      exact ⟨fun e => (h i).1 (congrArg Prod.snd e),fun e => (h i).2 (congrArg Prod.snd e)⟩
    exact after.1 _ free
  have caps (i) : g (C.a i) = g (succH (C.a i)) ∧
      g (φ (C.a i)) = g (φ (succH (C.a i))) := by
    rw [seam,seam]
    exact after.2 ⟨i,()⟩
  have all := one g (C.reconnect g fixed caps)
  have flat (j : Fin 2) (x : Fin w) : f (j,x) = g (C.a 0) := by
    fin_cases j
    · exact all x _
    · exact (seam _).symm.trans (all _ _)
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact (flat i x).trans (flat j y).symm

include C in
theorem mixed (hw : 6 ≤ w) (one : SingleOrbit φ) :
    Decorated (by decide : 2 ≤ 2) (by omega : 3 ≤ w) φ 0 := by
  let idx := Equiv.prodCongr (Equiv.swap (0 : Fin 3) 2) (Equiv.refl (Cell 2 w))
  let G := graph (by decide : 2 ≤ 2) (by omega : 3 ≤ w) φ
  have size : 2 ≤ Fintype.card (Cell 2 w) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega
  have rim (v) : G.Uses v (C.outer.next v) (idx (0,v)) := by
    rcases v with ⟨j,x⟩
    fin_cases j <;> exact .inl ⟨rfl,rfl⟩
  have rib (i : Fin 2) (v) : G.Uses v ((C.inner i).next v) (idx (i.succ,v)) := by
    fin_cases i <;> exact .inl ⟨rfl,rfl⟩
  obtain ⟨p,hits,conn,base,arms⟩ := C.trade.painted G size idx rim rib (C.outer_one one) C.inner_one
  refine ⟨p,hits,conn,?_⟩
  intro c
  cases c using Fin.cases with
  | zero =>
    have small : (Finset.univ.image (tip C.a)).card < (Finset.univ : Finset (Fin w)).card := by
      have h : (Finset.univ.image (tip C.a)).card ≤ (Finset.univ : Finset (Fin 2 × Bool)).card :=
        Finset.card_image_le
      simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h ⊢
      omega
    obtain ⟨x,_,free⟩ := Finset.exists_mem_notMem_of_card_lt_card small
    refine ⟨x,base (0,x) ?_⟩
    rintro ⟨i,⟨⟩⟩
    exact ⟨fun h => free (Finset.mem_image.mpr ⟨(i,false),Finset.mem_univ _,(congrArg Prod.snd h).symm⟩),
      fun h => free (Finset.mem_image.mpr ⟨(i,true),Finset.mem_univ _,(congrArg Prod.snd h).symm⟩)⟩
  | succ i => exact ⟨C.a i,arms i ()⟩

end Alspach8Reg.Grid.Chords
