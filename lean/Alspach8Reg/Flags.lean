module

public import Alspach8Reg.QuarticQuotients
public import Alspach8Reg.TourIncidence

@[expose] public section

namespace Alspach8Reg.QuarticMarking

variable {A : Type} [AddCommGroup A] [Fintype A] (M : QuarticMarking A)
  (number : A ≃ Fin (Fintype.card A))

abbrev Physical := {p : Fin 4 × A // M.IsTail number p}

omit [Fintype A] in
theorem back_step (i : Fin 4) (x : A) : x + M.inc i + M.inc (M.rev i) = x := by
  rw [M.neg, add_neg_cancel_right]

theorem opposite (i : Fin 4) (x : A) (h : M.IsTail number (i,x)) :
    ¬ M.IsTail number (M.rev i, x + M.inc i) := by
  change i < M.rev i ∨ M.rev i = i ∧ number x < number (x + M.inc i) at h
  change ¬ (M.rev i < M.rev (M.rev i) ∨ M.rev (M.rev i) = M.rev i ∧
    number (x + M.inc i) < number (x + M.inc i + M.inc (M.rev i)))
  rw [M.involutive, M.back_step]
  omega

noncomputable def flag (i : Fin 4) (x : A) : M.Physical number := by
  classical
  exact if h : M.IsTail number (i,x) then ⟨(i,x),h⟩
    else ⟨_,M.tail_reverse number i x h⟩

theorem flag_cases (i : Fin 4) (x : A) :
    (M.flag number i x).val = (i,x) ∨
    (M.flag number i x).val = (M.rev i, x + M.inc i) := by
  unfold flag
  split
  · exact .inl rfl
  · exact .inr rfl

theorem flag_self (e : M.Physical number) : M.flag number e.val.1 e.val.2 = e := by
  rcases e with ⟨⟨i,x⟩,h⟩
  change M.flag number i x = _
  simp [flag, h]

theorem flag_rev (i : Fin 4) (x : A) :
    M.flag number (M.rev i) (x + M.inc i) = M.flag number i x := by
  apply Subtype.ext
  by_cases h : M.IsTail number (i,x)
  · simp [flag, h, M.opposite number i x h, M.involutive i, M.back_step]
  · simp [flag, h, M.tail_reverse number i x h]

theorem flag_uses (i : Fin 4) (x : A) :
    (M.graph number).Uses x (x + M.inc i) (M.flag number i x) := by
  change SameUndirEdge x (x + M.inc i) (M.flag number i x).val.2
    ((M.flag number i x).val.2 + M.inc (M.flag number i x).val.1)
  rcases M.flag_cases number i x with h | h
  · rw [h]
    exact .refl _ _
  · rw [h]
    exact .inr ⟨(M.back_step i x).symm, rfl⟩

theorem flag_eq {i j : Fin 4} {x y : A} (h : M.flag number i x = M.flag number j y) :
    (i = j ∧ x = y) ∨ (M.rev i = j ∧ x + M.inc i = y) := by
  have g := congrArg Subtype.val h
  rcases M.flag_cases number i x with a | a <;>
    rcases M.flag_cases number j y with b | b <;> rw [a,b] at g
  · exact .inl (Prod.mk.inj g)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
    exact .inr ⟨M.involutive _, M.back_step _ _⟩
  · exact .inr (Prod.mk.inj g)
  · obtain ⟨e,f⟩ := Prod.mk.inj g
    have eq := M.rev.injective e
    rw [eq] at f
    exact .inl ⟨eq, add_right_cancel f⟩

theorem flag_inj (x : A) : Function.Injective (fun i => M.flag number i x) := by
  intro i j h
  rcases M.flag_eq number h with a | a
  · exact a.1
  · exact (M.nonzero i (add_left_cancel (a.2.trans (add_zero x).symm))).elim

/-- A factor orientation numbers the four incidences at each vertex.
The other end of an outgoing incidence has the incoming number of the same colour. -/
def Step (o : Fin 2 → A → Fin 4) (c : Fin 2) (x : A) := x + M.inc (o c x)

theorem weave (hn : 2 ≤ Fintype.card A) (o b : Fin 2 → A → Fin 4)
    (marks : ∀ x, Function.Bijective (fun z : Bool × Fin 2 =>
      if z.1 then b z.2 x else o z.2 x))
    (turn : ∀ c x, M.rev (o c x) = b c (M.Step o c x))
    (conn : ∀ c (f : A → ℤ), (∀ x, f (M.Step o c x) = f x) → ∀ x y, f x = f y) :
    HasEdgeIdKHamiltonDecomp (M.graph number) 2 := by
  have bij (c) : Function.Bijective (M.Step o c) := by
    apply bijective_of_injection
    refine ⟨?_, rfl⟩
    intro x y h
    have eq : o c x = o c y := M.rev.injective (by rw [turn, turn, h])
    unfold Step at h
    rw [eq] at h
    exact add_right_cancel h
  let g (z : Fin 2 × A) := M.flag number (o z.1 z.2) z.2
  have gb : Function.Bijective g := by
    constructor
    · rintro ⟨c,x⟩ ⟨d,y⟩ h
      rcases M.flag_eq number (i := o c x) (j := o d y) (x := x) (y := y) h with
        ⟨he,rfl⟩ | ⟨he,hy⟩
      · have eq : (false,c) = (false,d) := (marks x).1 he
        exact Prod.ext (congrArg Prod.snd eq) rfl
      · change M.Step o c x = y at hy
        rw [turn,hy] at he
        have eq : (true,c) = (false,d) := (marks y).1 he
        cases eq
    · intro e
      obtain ⟨⟨v,c⟩,h⟩ := (marks e.val.2).2 e.val.1
      cases v
      · change o c e.val.2 = e.val.1 at h
        exact ⟨(c,e.val.2), by change M.flag number (o c _) _ = e; rw [h, M.flag_self]⟩
      · change b c e.val.2 = e.val.1 at h
        obtain ⟨x,hx⟩ := (bij c).2 e.val.2
        refine ⟨(c,x), ?_⟩
        change M.flag number (o c x) x = e
        rw [← M.flag_rev]
        change M.flag number (M.rev (o c x)) (M.Step o c x) = e
        rw [turn,hx,h,M.flag_self]
  let P : FactorPlan (M.graph number) 2 :=
    { next := fun c => Equiv.ofBijective _ (bij c)
      edge := Equiv.ofBijective _ gb
      uses := fun c x => M.flag_uses number (o c x) x
      connected := conn }
  exact P.tours hn

end Alspach8Reg.QuarticMarking
