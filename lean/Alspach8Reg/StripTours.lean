module

public import Alspach8Reg.StripSquares

@[expose] public section

namespace Alspach8Reg.Strip.Family

open Strands

variable {X E : Type} {s d : ℕ} (P : Family X s) (b : Fin s → Bool)

theorem fibre_one [Fintype X] (i : Fin s) (d : ℕ) : (P.fibre b d i).OneCircuit := by
  refine sign_test _ _ (P.fibre b d i) Finset.univ ?_ ?_ (.inl rfl)
  · intro f fixed along
    have eq (j : Fin (d+1)) (x y : X) : f (j,x) = f (j,y) :=
      P.tour i (fun z => f (j,z)) (fun z => fixed (j,z)) x y
    have move (j : Fin d) (x : X) : f (j.castSucc,x) = f (j.succ,x) :=
      (eq _ x (P.low b i j)).trans
        ((along j (Finset.mem_univ _)).trans (eq _ (P.low b i j) x))
    have all (j : Fin (d+1)) (x : X) : f (j,x) = f (0,x) := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => exact (move j x).symm.trans ih
    rintro ⟨j,x⟩ ⟨t,y⟩
    exact (all j x).trans ((eq 0 x y).trans (all t y).symm)
  · intro j _
    let cut (z : Cell X d) := decide (z.1.val ≤ j.val)
    refine ⟨cut,fun _ => rfl,?_,?_⟩
    · change decide (j.val ≤ j.val) ≠ decide (j.val+1 ≤ j.val)
      simp
    · intro t _ ne
      change decide (t.val ≤ j.val) = decide (t.val+1 ≤ j.val)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega

theorem spare (i : Fin s) (j : Fin d) :
    (P.horizontal b (Equiv.refl X) d).Intact
      (j.castSucc,P.u i (other (side (b i) j.val))) := by
  rintro ⟨l,t⟩
  have loose (a : Fin 3) (he : (j.castSucc,P.u i (other (side (b i) j.val))) =
      (t.castSucc,P.u l a)) : i = l ∧ j = t ∧ other (side (b i) j.val) = a :=
    ⟨(P.unique (Prod.mk.inj he).2).1,Fin.castSucc_inj.mp (Prod.mk.inj he).1,
      (P.unique (Prod.mk.inj he).2).2⟩
  constructor
  · intro h
    obtain ⟨rfl,rfl,g⟩ := loose (start (side (b l) t.val)) h
    exact (by decide : ∀ v : Bool, other v ≠ start v) _ g
  · intro h
    obtain ⟨rfl,rfl,g⟩ := loose (stop (side (b l) t.val)) h
    exact (by decide : ∀ v : Bool, other v ≠ stop v) _ g

variable [DecidableEq X]

theorem exterior_one (φ : Equiv.Perm X) (hd : 0 < d)
    (chosen : Closing d φ P.u b) : (P.horizontal b φ d).OneCircuit := by
  intro v after a z
  let F (p : Cell X d) := decide (v p = v z)
  let f (n : ℕ) (x : X) := F (⟨n % (d+1),Nat.mod_lt _ (by omega)⟩,x)
  have value (j : Fin (d+1)) (x : X) : f j.val x = F (j,x) := by
    unfold f
    rw [show (⟨j.val % (d+1),Nat.mod_lt _ (by omega)⟩ : Fin (d+1)) = j from
      Fin.ext (Nat.mod_eq_of_lt j.isLt)]
  have same {p q} (e : v p = v q) : F p = F q := by unfold F; rw [e]
  have travel (j : Fin d) (x : X) (ok : (P.horizontal b φ d).Intact (j.castSucc,x)) :
      f j.val x = f (j.val+1) x := by
    change f j.castSucc.val x = f j.succ.val x
    rw [value j.castSucc,value j.succ]
    apply same
    rw [← open_step φ j x]
    exact (after.1 _ ok).symm
  have seam (x : X) : f d x = f 0 (φ x) := by
    have intact : (P.horizontal b φ d).Intact (Fin.last d,x) := by
      rintro ⟨i,j⟩
      have diff : ∀ y : X, (Fin.last d,x) ≠ (j.castSucc,y) :=
        fun y h => j.isLt.ne (congrArg (fun p : Cell X d => p.1.val) h).symm
      exact ⟨diff _,diff _⟩
    change f (Fin.last d).val x = f (0 : Fin (d+1)).val (φ x)
    rw [value (Fin.last d),value 0]
    apply same
    rw [← seam_step φ d x]
    exact (after.1 _ intact).symm
  have free (x) (hx : Untouched P.u x) (j : ℕ) (hj : j < d) : f j x = f (j+1) x := by
    refine travel ⟨j,hj⟩ x ?_
    rintro ⟨i,t⟩
    have avoid (a : Fin 3) (h : x = P.u i a) : False :=
      hx (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,in_piece.mpr ⟨a,h.symm⟩⟩)
    exact ⟨fun h => avoid (start (side (b i) t.val)) (congrArg Prod.snd h),
      fun h => avoid (stop (side (b i) t.val)) (congrArg Prod.snd h)⟩
  have trace (i : Fin s) (n : ℕ) (hn : n < d) :
      cap (side (b i) n) (row P.u i (f n)) (row P.u i (f (n+1))) := by
    let j : Fin d := ⟨n,hn⟩
    have caps : v (j.castSucc,P.low b i j) = v (j.castSucc,P.high b i j) ∧
        v (exterior φ d (j.castSucc,P.low b i j)) =
        v (exterior φ d (j.castSucc,P.high b i j)) := after.2 ⟨i,j⟩
    rw [open_step,open_step] at caps
    have before : f n (P.low b i j) = f n (P.high b i j) := by
      change f j.castSucc.val _ = f j.castSucc.val _
      rw [value j.castSucc,value j.castSucc]; exact same caps.1
    have last : f (n+1) (P.low b i j) = f (n+1) (P.high b i j) := by
      change f j.succ.val _ = f j.succ.val _
      rw [value j.succ,value j.succ]; exact same caps.2
    have pass := travel j _ (P.spare b i j)
    change cap (side (b i) j.val) _ _
    unfold low high at before last
    cases h : side (b i) j.val <;> rw [h] at before last pass <;> exact ⟨before,last,pass⟩
  have eq := constant hd chosen f seam free trace a.2 z.2 a.1.val (by omega)
  have base := constant hd chosen f seam free trace z.2 z.2 z.1.val (by omega)
  have both := eq.trans base.symm
  rw [value,value] at both
  change F a = F z at both
  simpa [F] using both

/-- A primitive exterior with an even number of ordinary interfaces can
absorb one disjoint two-edge path from every inner Hamilton order. -/
theorem decompose [Fintype X] [Fintype E] (φ : Equiv.Perm X) (one : SingleOrbit φ)
    (hd : 0 < d) (he : d % 2 = 0) (G : EdgeIdGraph (Cell X d) E)
    (hn : 2 ≤ Fintype.card (Cell X d)) (idx : Fin (s+1) × Cell X d ≃ E)
    (rim : ∀ x, G.Uses x (exterior φ d x) (idx (0,x)))
    (rib : ∀ i x, G.Uses x (P.vertical d i x) (idx (i.succ,x))) :
    HasEdgeIdKHamiltonDecomp G (s+1) := by
  obtain ⟨v,hv⟩ := close_even he P.sep one
  exact (P.trades v φ d).tours G hn idx rim rib
    (P.exterior_one v φ hd hv) (fun i => P.fibre_one v i d)

end Alspach8Reg.Strip.Family
