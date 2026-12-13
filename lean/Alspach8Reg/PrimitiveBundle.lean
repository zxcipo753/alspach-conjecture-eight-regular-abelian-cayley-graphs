module

public import Alspach8Reg.BundleFrames
public import Alspach8Reg.ThreeResidues

@[expose] public section

namespace Alspach8Reg

open Grid

theorem FactorPlan.of_tours {V E : Type} [Fintype V] {k : ℕ} {G : EdgeIdGraph V E}
    (sol : HasEdgeIdKHamiltonDecomp G k) : Nonempty (FactorPlan G k) := by
  obtain ⟨hn,v,e,bij,part,step⟩ := sol
  let t (c) := Equiv.ofBijective _ (bij c)
  let next (c) := ((t c).symm.trans (circle (Fintype.card V))).trans (t c)
  let tail : Fin k × V ≃ Fin k × Fin (Fintype.card V) :=
    { toFun z := (z.1,(t z.1).symm z.2)
      invFun z := (z.1,t z.1 z.2)
      left_inv := by rintro ⟨c,x⟩; simp
      right_inv := by rintro ⟨c,x⟩; simp }
  let idx := tail.trans (Equiv.ofBijective _ part)
  refine ⟨next,idx,?_,?_⟩
  · intro c x
    obtain ⟨i,rfl⟩ := (t c).surjective x
    change G.Uses (t c i) (t c (circle _ ((t c).symm (t c i)))) (e c ((t c).symm (t c i)))
    rw [Equiv.symm_apply_apply]
    exact step _ _
  · intro c f hf x y
    obtain ⟨i,rfl⟩ := (t c).surjective x
    obtain ⟨j,rfl⟩ := (t c).surjective y
    refine Strip.circle_one _ (fun a => f (t c a)) ?_ i j
    intro a
    have h := hf (t c a)
    simpa only [next,Equiv.trans_apply,Equiv.symm_apply_apply] using h

namespace RotationBundle

variable {w s d : ℕ} (B : RotationBundle (s+2) w (d+1))

noncomputable def ringMoves : Moves (Cell (d+1) w) (Fin 2) where
  go c z := if c = 0 then B.move (0 : Fin (s+1)) z else (z.1,succH z.2)
  ne := by
    intro c z
    split
    · exact B.move_ne _ _
    · intro h
      exact cycNext_ne (le_trans (by decide : 2 ≤ 3) B.width) z.2 (congrArg Prod.snd h.symm)

noncomputable def restMoves : Moves (Cell (d+1) w) (Fin s) where
  go i := B.move i.succ
  ne i := B.move_ne i.succ

theorem ring_tours (small : B.count (0 : Fin (s+1)) = 1 ∨ B.count (0 : Fin (s+1)) = 3 ∧ d%2 = 0)
    (hn : 2 ≤ Fintype.card (Cell (d+1) w)) :
    HasEdgeIdKHamiltonDecomp B.ringMoves.graph 2 := by
  let φ := rotatePerm B.width (B.voltage (0 : Fin (s+1)))
  let f := B.frame (0 : Fin (s+1))
  let idx := Equiv.prodCongr (Equiv.refl (Fin 2)) f
  have hd := B.columns
  apply Strip.put_back f
  let G := Strip.pull B.ringMoves.graph f
  have rim (z) : G.Uses z (Strip.exterior φ d z) (idx (0,z)) :=
    Strip.pull_uses (G := B.ringMoves.graph) (f := f) (.inl ⟨rfl,B.straight (0 : Fin (s+1)) z⟩)
  have rib (i : Fin 1) (z) : G.Uses z (z.1,succH z.2) (idx (i.succ,z)) := by
    fin_cases i
    exact Strip.pull_uses (G := B.ringMoves.graph) (f := f)
      (.inl ⟨rfl,B.vertical_frame (0 : Fin (s+1)) z.1 z.2⟩)
  rcases small with unit | ⟨three,even⟩
  · exact Strip.common_order (s := 1) B.width φ (Strip.rotation_one _ unit)
      (by omega) (.inr rfl) G hn idx rim rib
  · exact Strip.common_three (s := 0) (r := B.voltage (0 : Fin (s+1))) B.width B.width three
      (by omega) even G hn idx rim rib

theorem rest_tours (unit : ∀ i : Fin s, B.count i.succ = 1) (hn : 2 ≤ Fintype.card (Cell (d+1) w)) :
    HasEdgeIdKHamiltonDecomp B.restMoves.graph s := by
  let p (i : Fin s) :=
    (((B.frame i.succ).symm).trans
      (Strip.exterior (rotatePerm B.width (B.voltage i.succ)) d)).trans (B.frame i.succ)
  have go (i : Fin s) (z : Cell (d+1) w) : p i z = B.move i.succ z := by
    unfold p
    rw [Equiv.trans_apply,Equiv.trans_apply,straight,Equiv.apply_symm_apply]
  let P : FactorPlan B.restMoves.graph s :=
    { next := p
      edge := Equiv.refl _
      uses := fun i z => .inl ⟨rfl,go i z⟩
      connected := by
        intro i f h
        exact B.one_move i.succ (unit _) f (fun z => by rw [← go]; exact h z) }
  exact P.tours hn

def slot : (Fin 2 ⊕ Fin s) × Cell (d+1) w → Id (s+2) w (d+1)
  | (.inl c,z) => if c = 0 then .inr ((0 : Fin (s+1)),(B.order (0 : Fin (s+1))).symm z.1,z.2) else .inl z
  | (.inr i,z) => .inr (i.succ,(B.order i.succ).symm z.1,z.2)

theorem slots : Function.Bijective B.slot := by
  apply bijective_of_surjection
  constructor
  · rintro (z | ⟨i,j,x⟩)
    · exact ⟨(.inl 1,z),rfl⟩
    · change Fin (s+1) at i
      cases i using Fin.cases with
      | zero =>
        refine ⟨(.inl 0,B.order (0 : Fin (s+1)) j,x),?_⟩
        simp [slot]
      | succ i =>
        refine ⟨(.inr i,B.order i.succ j,x),?_⟩
        simp [slot]
  · simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Id,show s+2-1 = s+1 by omega]
    ring

theorem slot_uses (p : (Fin 2 ⊕ Fin s) × Cell (d+1) w) :
    B.graph.Uses p.2 ((B.ringMoves.union B.restMoves).go p.1 p.2) (B.slot p) := by
  have link (i : Fin (s+1)) (j : Fin (d+1)) (x : Fin w) :
      B.graph.Uses (j,x) (B.move i (j,x)) (.inr (i,(B.order i).symm j,x)) := by
    exact .inl ⟨Prod.ext ((B.order i).apply_symm_apply j).symm rfl,rfl⟩
  rcases p with ⟨c | i,j,x⟩
  · rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
    · exact link 0 j x
    · exact .inl ⟨rfl,rfl⟩
  · exact link i.succ j x

theorem root_and_tours (root : B.count (0 : Fin (s+1)) = 1 ∨ B.count (0 : Fin (s+1)) = 3 ∧ d%2 = 0)
    (unit : ∀ i : Fin s, B.count i.succ = 1) :
    HasEdgeIdKHamiltonDecomp B.graph (s+2) := by
  have hn : 2 ≤ Fintype.card (Cell (d+1) w) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact le_trans (by decide : 2 ≤ 3*3) (Nat.mul_le_mul B.columns B.width)
  have dec := Moves.join _ _ (B.ring_tours root hn) (B.rest_tours unit hn)
  rw [Nat.add_comm 2 s] at dec
  exact dec.transport (Equiv.refl _) (Equiv.ofBijective _ B.slots) B.slot_uses

theorem primitive {k w N : ℕ} (B : RotationBundle k w N) (hk : 2 ≤ k)
    (unit : ∀ i, B.count i = 1) : Nonempty (FactorPlan B.graph k) := by
  obtain ⟨s,rfl⟩ : ∃ s, k = s+2 := ⟨k-2,by omega⟩
  have hn := B.columns
  obtain ⟨d,rfl⟩ : ∃ d, N = d+1 := ⟨N-1,by omega⟩
  exact FactorPlan.of_tours (B.root_and_tours (.inl (unit (0 : Fin (s+1)))) (fun i => unit i.succ))

variable {k N : ℕ}

/-- Relabel the exterior colours, preserving the order and shift attached
to each original edge slot. The vertical copies keep their original IDs. -/
def rearrange (B : RotationBundle k w N) (p : Equiv.Perm (Fin (k-1))) :
    RotationBundle k w N :=
  ⟨B.width,B.columns,fun c => B.order (p c),fun c => B.shift (p c)⟩

theorem undo_rearrange (B : RotationBundle k w N) (p : Equiv.Perm (Fin (k-1)))
    (solution : HasEdgeIdKHamiltonDecomp (B.rearrange p).graph k) :
    HasEdgeIdKHamiltonDecomp B.graph k := by
  let e : Equiv.Perm (Id k w N) := Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr p (Equiv.refl _))
  apply solution.transport (Equiv.refl _) e
  rintro (⟨i,x⟩ | ⟨c,i,x⟩) <;> exact .inl ⟨rfl,rfl⟩

def LoneThree (B : RotationBundle k w N) : Prop :=
  Odd N ∧ ∃ i, B.count i = 3 ∧ ∀ j, j ≠ i → B.count j = 1

theorem lone_three (B : RotationBundle k w N) (hk : 2 ≤ k) (h : B.LoneThree) :
    Nonempty (FactorPlan B.graph k) := by
  obtain ⟨s,rfl⟩ : ∃ s, k = s+2 := ⟨k-2,by omega⟩
  obtain ⟨⟨n,rfl⟩,i,three,unit⟩ := h
  let p := Equiv.swap (0 : Fin (s+1)) i
  have zero : p 0 = i := Equiv.swap_apply_left _ _
  apply FactorPlan.of_tours
  apply B.undo_rearrange p
  apply (B.rearrange p).root_and_tours
  · right
    change B.count (p 0) = 3 ∧ (2*n)%2 = 0
    rw [zero]
    exact ⟨three,by omega⟩
  · intro j
    exact unit (p j.succ) (fun eq => Fin.succ_ne_zero j (p.injective (eq.trans zero.symm)))

end RotationBundle

end Alspach8Reg
