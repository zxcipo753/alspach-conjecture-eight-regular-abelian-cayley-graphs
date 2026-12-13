module

public import Alspach8Reg.SwitchTours

@[expose] public section

namespace Alspach8Reg

/-- All the inner colours trade squares with the same exterior colour.
Each inner colour may use a different number of squares. -/
structure Trades (V : Type) (s : ℕ) (J : Fin s → Type) where
  outer : Surgery V (Sigma J)
  inner : ∀ i, Surgery V (J i)
  outside : ∀ p, outer.square p = true
  inside : ∀ i j, (inner i).square j = true
  corner : ∀ i j, outer.a ⟨i,j⟩ = (inner i).a j
  along : ∀ i j, outer.b ⟨i,j⟩ = (inner i).next ((inner i).a j)
  across : ∀ i j, (inner i).b j = outer.next (outer.a ⟨i,j⟩)
  far : ∀ i j, outer.next (outer.b ⟨i,j⟩) = (inner i).next ((inner i).b j)

namespace Trades

variable {V E : Type} {s : ℕ} {J : Fin s → Type} (D : Trades V s J)

def outerSlot (p : (Sigma J) × Bool) : Fin (s+1) × V :=
  (0,if p.2 then D.outer.b p.1 else D.outer.a p.1)

def innerSlot (p : (Sigma J) × Bool) : Fin (s+1) × V :=
  (p.1.1.succ,if p.2 then (D.inner p.1.1).b p.1.2 else (D.inner p.1.1).a p.1.2)

theorem swap_slots : ∃ g : Equiv.Perm (Fin (s+1) × V),
    (∀ t, g (D.outerSlot t) = D.innerSlot t) ∧
    (∀ t, g (D.innerSlot t) = D.outerSlot t) ∧
    (∀ x, D.outer.Intact x → g (0,x) = (0,x)) ∧
    ∀ i x, (D.inner i).Intact x → g (i.succ,x) = (i.succ,x) := by
  let p (z : ((Sigma J) × Bool) × Bool) := if z.2 then D.innerSlot z.1 else D.outerSlot z.1
  have inj : Function.Injective p := by
    rintro ⟨t,b⟩ ⟨u,c⟩ eq
    cases b <;> cases c
    · exact Prod.ext (D.outer.distinct (congrArg Prod.snd eq)) rfl
    · exact (Fin.succ_ne_zero u.1.1 (congrArg Prod.fst eq).symm).elim
    · exact (Fin.succ_ne_zero t.1.1 (congrArg Prod.fst eq)).elim
    · rcases t with ⟨⟨i,j⟩,a⟩
      rcases u with ⟨⟨l,h⟩,d⟩
      have same : i.succ = l.succ := congrArg Prod.fst eq
      have il : i = l := Fin.succ_injective _ same
      subst l
      have e : (j,a) = (h,d) := (D.inner i).distinct (congrArg Prod.snd eq)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rfl
  obtain ⟨g,swap,away⟩ := Surgery.permutePairs p inj
  refine ⟨g,fun t => swap (t,false),fun t => swap (t,true),?_,?_⟩
  · intro x hx
    apply away
    rintro ⟨⟨t,b⟩,c⟩ eq
    cases c
    · have h := (congrArg Prod.snd eq).symm
      cases b
      · exact (hx t).1 h
      · exact (hx t).2 h
    · exact Fin.succ_ne_zero t.1 (congrArg Prod.fst eq)
  · intro i x hx
    apply away
    rintro ⟨⟨⟨l,j⟩,b⟩,c⟩ eq
    cases c
    · exact Fin.succ_ne_zero i (congrArg Prod.fst eq).symm
    · have same : l.succ = i.succ := congrArg Prod.fst eq
      have li : l = i := Fin.succ_injective _ same
      subst l
      have h := (congrArg Prod.snd eq).symm
      cases b
      · exact (hx j).1 h
      · exact (hx j).2 h

/-- Apply all trades to their actual input edges. This lemma needs the
commuting square at each chosen position only. -/
theorem painted [Fintype V] (G : EdgeIdGraph V E)
    (hn : 2 ≤ Fintype.card V) (idx : Fin (s+1) × V ≃ E)
    (rim : ∀ x, G.Uses x (D.outer.next x) (idx (0,x)))
    (rib : ∀ i x, G.Uses x ((D.inner i).next x) (idx (i.succ,x)))
    (outer : D.outer.OneCircuit) (inner : ∀ i, (D.inner i).OneCircuit) :
    ∃ p : E → Ink (s+1), (∀ x u, Hits G p x u) ∧ MonochromeConnected G p ∧
      (∀ x, D.outer.Intact x → (p (idx (0,x))).1 = 0) ∧
      ∀ i j, (p (idx (0,D.outer.a ⟨i,j⟩))).1 = i.succ := by
  obtain ⟨g,left,right,still,keep⟩ := D.swap_slots
  let e := g.trans idx
  have along : D.outer.Realizes G (fun x => e (0,x)) := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      change G.Uses _ _ (idx (g (0,x)))
      rw [still x hx]
      exact rim x
    · rintro ⟨i,j⟩
      change G.Uses _ _ (idx (g (D.outerSlot (⟨i,j⟩,false))))
      rw [left,Surgery.leftEnd,ite_eq_left (D.outside _),D.corner,D.along]
      exact rib i _
    · rintro ⟨i,j⟩
      change G.Uses _ _ (idx (g (D.outerSlot (⟨i,j⟩,true))))
      rw [left,Surgery.rightEnd,Surgery.secondEnd,ite_eq_left (D.outside _),ite_eq_left (D.outside _),← D.across,D.far]
      exact rib i _
  have across (i : Fin s) : (D.inner i).Realizes G (fun x => e (i.succ,x)) := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      change G.Uses _ _ (idx (g (i.succ,x)))
      rw [keep i x hx]
      exact rib i x
    · intro j
      change G.Uses _ _ (idx (g (D.innerSlot (⟨i,j⟩,false))))
      rw [right,Surgery.leftEnd,ite_eq_left (D.inside _ _),← D.corner,D.across]
      exact rim _
    · intro j
      change G.Uses _ _ (idx (g (D.innerSlot (⟨i,j⟩,true))))
      rw [right,Surgery.rightEnd,Surgery.secondEnd,ite_eq_left (D.inside _ _),ite_eq_left (D.inside _ _),← D.along,← D.far]
      exact rim _
  obtain ⟨a,ha⟩ := D.outer.switched
  choose b hb using fun i => (D.inner i).switched
  let frame : Fin (s+1) → Ports.Frame V := Fin.cases a b
  have fit (c x) : G.Uses (frame c (x,false)).1 (frame c (x,true)).1 (e (c,x)) := by
    revert x
    cases c using Fin.cases with
    | zero => exact D.outer.uses ha along
    | succ i => exact (D.inner i).uses (hb i) (across i)
  have joined (c) : Ports.Joined (frame c) := by
    cases c using Fin.cases with
    | zero => exact D.outer.joined ha outer
    | succ i => exact (D.inner i).joined (hb i) (inner i)
  obtain ⟨p,col,hits,connected⟩ := Ports.colour G hn e frame fit joined
  refine ⟨p,hits,connected,?_,?_⟩
  · intro x hx
    have h := col 0 x
    rwa [show e (0,x) = idx (0,x) from congrArg idx (still _ hx)] at h
  · intro i j
    have h := col i.succ ((D.inner i).a j)
    have eq : e (i.succ,(D.inner i).a j) = idx (0,D.outer.a ⟨i,j⟩) :=
      congrArg idx (right (⟨i,j⟩,false))
    rwa [eq] at h

theorem tours [Fintype V] [Fintype E] (G : EdgeIdGraph V E)
    (hn : 2 ≤ Fintype.card V) (idx : Fin (s+1) × V ≃ E)
    (rim : ∀ x, G.Uses x (D.outer.next x) (idx (0,x)))
    (rib : ∀ i x, G.Uses x ((D.inner i).next x) (idx (i.succ,x)))
    (outer : D.outer.OneCircuit) (inner : ∀ i, (D.inner i).OneCircuit) :
    HasEdgeIdKHamiltonDecomp G (s+1) := by
  obtain ⟨p,hits,connected,_,_⟩ := D.painted G hn idx rim rib outer inner
  exact paint_tours G p hn (Fintype.card_congr idx.symm) hits connected

end Trades

end Alspach8Reg
