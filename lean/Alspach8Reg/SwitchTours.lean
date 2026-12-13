module

public import Alspach8Reg.Ports

@[expose] public section

namespace Alspach8Reg.Surgery

variable {V J : Type} (D : Surgery V J)

/-- A square interchanges the head of the first edge and the tail of
the second. For equal signs it is the two heads that interchange. -/
def address (t : J × Bool) : V × Bool :=
  if t.2 then (D.b t.1,!D.square t.1) else (D.a t.1,true)

theorem address_injective : Function.Injective D.address := by
  have fst (t : J × Bool) : (D.address t).1 = if t.2 then D.b t.1 else D.a t.1 := by
    unfold address
    split <;> rfl
  intro x y h
  apply D.distinct
  exact (fst x).symm.trans ((congrArg Prod.fst h).trans (fst y))

theorem permutePairs {Z T : Type} (p : T × Bool → Z) (inj : Function.Injective p) :
    ∃ g : Equiv.Perm Z,
    (∀ t, g (p t) = p (MatchingPair.flip t)) ∧
    ∀ z, (∀ t, p t ≠ z) → g z = z := by
  classical
  let g (z : Z) :=
    if h : ∃ t, p t = z then p (MatchingPair.flip h.choose) else z
  have atCut (t) : g (p t) = p (MatchingPair.flip t) := by
    unfold g
    split
    · rename_i h
      rw [inj h.choose_spec]
    · rename_i h
      exact (h ⟨t,rfl⟩).elim
  have away (z) (h : ∀ t, p t ≠ z) : g z = z := by
    unfold g
    split
    · rename_i e
      exact (h _ e.choose_spec).elim
    · rfl
  have inv (z) : g (g z) = z := by
    by_cases h : ∃ t, p t = z
    · obtain ⟨t,rfl⟩ := h
      rw [atCut,atCut,show MatchingPair.flip (MatchingPair.flip t) = t by simp [MatchingPair.flip]]
    · have e := away z (fun t he => h ⟨t,he⟩)
      rw [e,e]
  exact ⟨⟨g,g,inv,inv⟩,atCut,away⟩

theorem exchanges : ∃ g : Ports.Frame V,
    (∀ t, g (D.address t) = D.address (MatchingPair.flip t)) ∧
    ∀ z, (∀ t, D.address t ≠ z) → g z = z :=
  permutePairs _ D.address_injective

def reference : Ports.Frame V where
  toFun z := if z.2 then (D.next z.1,true) else z
  invFun z := if z.2 then (D.next.symm z.1,true) else z
  left_inv := by rintro ⟨x,b⟩; cases b <;> simp
  right_inv := by rintro ⟨x,b⟩; cases b <;> simp

def leftEnd (e : J) := if D.square e then D.b e else D.next (D.b e)
def rightEnd (e : J) := if D.square e then D.next (D.a e) else D.b e
def secondEnd (e : J) := if D.square e then D.next (D.b e) else D.next (D.a e)
def Intact (x : V) : Prop := ∀ e, x ≠ D.a e ∧ x ≠ D.b e

/-- The pair of endpoints in each original edge slot determines the
replacement. The auxiliary incidence permutation retains the two slots
even when an edge that was previously incoming now leaves the vertex. -/
structure Switched (a : Ports.Frame V) : Prop where
  intact : ∀ x, D.Intact x → (a (x,false)).1 = x ∧ (a (x,true)).1 = D.next x
  first : ∀ e, (a (D.a e,false)).1 = D.a e ∧ (a (D.a e,true)).1 = D.leftEnd e
  second : ∀ e, (a (D.b e,false)).1 = D.rightEnd e ∧ (a (D.b e,true)).1 = D.secondEnd e

theorem switched : ∃ a, D.Switched a := by
  obtain ⟨g,cut,away⟩ := D.exchanges
  have diff (i j) : D.a i ≠ D.b j := by
    intro eq
    have h : (i,false) = (j,true) := D.distinct eq
    cases h
  have atA (e) : g (D.a e,true) = (D.b e,!D.square e) := cut (e,false)
  have atB (e) : g (D.b e,!D.square e) = (D.a e,true) := cut (e,true)
  refine ⟨g.trans D.reference,?_,?_,?_⟩
  · intro x hx
    have same (b) : g (x,b) = (x,b) := by
      apply away
      rintro ⟨e,u⟩ h
      have eq := congrArg Prod.fst h
      cases u
      · exact (hx e).1 eq.symm
      · exact (hx e).2 eq.symm
    rw [Equiv.trans_apply,Equiv.trans_apply,same,same]
    exact ⟨rfl,rfl⟩
  · intro e
    have stay : g (D.a e,false) = (D.a e,false) := by
      apply away
      rintro ⟨j,u⟩ h
      cases u
      · have bad : true = false := congrArg Prod.snd h
        cases bad
      · exact diff e j (congrArg Prod.fst h).symm
    rw [Equiv.trans_apply,Equiv.trans_apply,stay,atA]
    cases h : D.square e <;> simp [reference,leftEnd,h]
  · intro e
    have stay : g (D.b e,D.square e) = (D.b e,D.square e) := by
      apply away
      rintro ⟨j,u⟩ h
      cases u
      · exact diff j e (congrArg Prod.fst h)
      · have eq : (j,true) = (e,true) := D.distinct (congrArg Prod.fst h)
        have ne : (!D.square j) = D.square e := congrArg Prod.snd h
        have je : j = e := congrArg Prod.fst eq
        rw [je] at ne
        cases h' : D.square e <;> simp [h'] at ne
    have changeB := atB e
    rw [Equiv.trans_apply,Equiv.trans_apply]
    cases h : D.square e <;> simp [h] at stay changeB <;>
      simp [stay,changeB,rightEnd,secondEnd,h,reference]

theorem joined {a : Ports.Frame V} (h : D.Switched a) (one : D.OneCircuit) : Ports.Joined a := by
  intro f hf
  apply one f
  constructor
  · intro x hx
    have he := hf x
    rw [(h.intact x hx).1,(h.intact x hx).2] at he
    exact he.symm
  · intro e
    have u := hf (D.a e)
    have v := hf (D.b e)
    rw [(h.first e).1,(h.first e).2] at u
    rw [(h.second e).1,(h.second e).2] at v
    cases g : D.square e <;> simp [leftEnd,rightEnd,secondEnd,g] at u v ⊢
    · exact ⟨u,v.symm⟩
    · exact ⟨u,v⟩

def Realizes {E : Type} (G : EdgeIdGraph V E) (slot : V → E) : Prop :=
  (∀ x, D.Intact x → G.Uses x (D.next x) (slot x)) ∧
    (∀ e, G.Uses (D.a e) (D.leftEnd e) (slot (D.a e))) ∧
    ∀ e, G.Uses (D.rightEnd e) (D.secondEnd e) (slot (D.b e))

theorem uses {E : Type} {G : EdgeIdGraph V E} {slot : V → E} {a : Ports.Frame V}
    (h : D.Switched a) (fit : D.Realizes G slot) (x : V) :
    G.Uses (a (x,false)).1 (a (x,true)).1 (slot x) := by
  by_cases hx : D.Intact x
  · rw [(h.intact x hx).1,(h.intact x hx).2]
    exact fit.1 x hx
  unfold Intact at hx
  obtain ⟨e,ne⟩ := not_forall.mp hx
  by_cases eq : x = D.a e
  · rw [eq,(h.first e).1,(h.first e).2]
    exact fit.2.1 e
  have eq' : x = D.b e := Classical.byContradiction fun g => ne ⟨eq,g⟩
  rw [eq',(h.second e).1,(h.second e).2]
  exact fit.2.2 e

/-- One link set per colour, with no common orientation requirement.
The edge bijection certifies conservation of physical copies. -/
theorem tours {E : Type} [Fintype V] [Fintype E] {k : ℕ}
    (G : EdgeIdGraph V E) (hn : 2 ≤ Fintype.card V)
    (links : Fin k → Type) (D : ∀ c, Surgery V (links c))
    (idx : Fin k × V ≃ E) (fit : ∀ c, (D c).Realizes G (fun x => idx (c,x)))
    (one : ∀ c, (D c).OneCircuit) : HasEdgeIdKHamiltonDecomp G k := by
  choose a ha using fun c => (D c).switched
  exact Ports.tours G hn idx a (fun c => (D c).uses (ha c) (fit c))
    (fun c => (D c).joined (ha c) (one c))

end Alspach8Reg.Surgery
