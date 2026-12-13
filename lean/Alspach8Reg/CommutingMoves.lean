module

public import Alspach8Reg.PrimeBounds

@[expose] public section

namespace Alspach8Reg

/-- A label specifies a move from every vertex. Edge identifiers always
remember the initial vertex, including for coincident moves. -/
structure Moves (V I : Type) where
  go : I → V → V
  ne : ∀ i v, go i v ≠ v

namespace Moves

variable {V I J : Type} (D : Moves V I)

def graph : EdgeIdGraph V (I × V) where
  ends z := (z.2,D.go z.1 z.2)
  no_loops _ := (D.ne _ _).symm

def arc (x y : V) : Prop := ∃ i, D.go i x = y

abbrev reaches := Relation.ReflTransGen D.arc

def Transitive : Prop := ∀ x y, D.reaches x y

def Commutes : Prop := ∀ i j x, D.go i (D.go j x) = D.go j (D.go i x)

def Central (f : V → V) : Prop := ∀ i x, f (D.go i x) = D.go i (f x)

theorem central_unique (tr : D.Transitive) (z : V) {f g : V → V}
    (hf : D.Central f) (hg : D.Central g) (h : f z = g z) : f = g := by
  funext x
  have reach := tr z x
  induction reach with
  | refl => exact h
  | tail _ step ih =>
    obtain ⟨i,rfl⟩ := step
    rw [hf,hg,ih]

theorem central_exists (tr : D.Transitive) (co : D.Commutes) (z x : V) :
    ∃ f, D.Central f ∧ f z = x := by
  have reach := tr z x
  induction reach with
  | refl => exact ⟨id,fun _ _ => rfl,rfl⟩
  | tail _ step ih =>
    obtain ⟨i,rfl⟩ := step
    obtain ⟨f,hf,hz⟩ := ih
    refine ⟨fun y => D.go i (f y),?_,congrArg (D.go i) hz⟩
    intro j y
    dsimp only
    rw [hf,co]

/-- A transitive family of commuting moves determines an abelian group
law after choosing the identity. This avoids a presentation by relations
for a ring with nonzero seam. -/
theorem regular_action (tr : D.Transitive) (co : D.Commutes) (z : V) :
    ∃ G : AddCommGroup V,
      let _ : AddCommGroup V := G
      ∀ i x, x + D.go i z = D.go i x := by
  choose t cent eval using D.central_exists tr co z
  have move (i x) : t (D.go i x) = D.go i ∘ t x := by
    apply D.central_unique tr z (cent _)
    · intro j y
      rw [Function.comp_apply,cent,co,Function.comp_apply]
    · rw [eval,Function.comp_apply,eval]
  have comm (x y) : t x y = t y x := by
    have reach := tr z y
    induction reach with
    | refl =>
      have h : t z = id := D.central_unique tr z (cent _) (fun _ _ => rfl) (eval z)
      exact (eval x).trans (congrFun h x).symm
    | tail _ step ih =>
      obtain ⟨i,rfl⟩ := step
      rw [cent,move,Function.comp_apply,ih]
  have assoc (x y) : t (t x y) = t x ∘ t y := by
    apply D.central_unique tr z (cent _)
    · intro i a
      rw [Function.comp_apply,cent,cent,Function.comp_apply]
    · rw [eval,Function.comp_apply,eval]
  have neg (x) : ∃ y, t y x = z := by
    obtain ⟨f,hf,hx⟩ := D.central_exists tr co x z
    exact ⟨f z,by rw [D.central_unique tr z (cent (f z)) hf (eval _),hx]⟩
  choose inv hi using neg
  let _ : Zero V := ⟨z⟩
  let _ : Add V := ⟨t⟩
  let _ : Neg V := ⟨inv⟩
  let G : AddCommGroup V :=
    { add := t
      zero := z
      neg := inv
      add_assoc := fun x y a => congrFun (assoc x y) a
      zero_add := fun x => (comm z x).trans (eval x)
      add_zero := eval
      add_comm := comm
      neg_add_cancel := hi
      nsmul := nsmulRec
      zsmul := zsmulRec }
  refine ⟨G,fun i x => ?_⟩
  change t x (D.go i z) = D.go i x
  rw [cent,eval]

def union (E : Moves V J) : Moves V (I ⊕ J) where
  go := Sum.elim D.go E.go
  ne := by
    rintro (i | j)
    · exact D.ne i
    · exact E.ne j

variable [Fintype V] {n : ℕ}

def Solves (V : Type) [Fintype V] (n : ℕ) :=
  ∀ [AddCommGroup V] (L : LabelledOrdinaryCayley V n), HasLabelledKHamiltonDecomp V n L

theorem abelian (tr : D.Transitive) (co : D.Commutes) (z : V)
    (twice : ∀ i x, D.go i (D.go i x) ≠ x) (e : Fin n ≃ I)
    (ih : Solves V n) : HasEdgeIdKHamiltonDecomp D.graph n := by
  obtain ⟨G,h⟩ := D.regular_action tr co z
  let _ : AddCommGroup V := G
  let d (i : Fin n) := D.go (e i) z
  have ordinary (i) : d i + d i ≠ 0 := by
    intro bad
    have a : z + d i + d i = D.go (e i) (D.go (e i) z) := by
      unfold d
      rw [h,h]
    apply twice (e i) z
    rw [← a,add_assoc,bad,add_zero]
  have conn (x y) : OrdinaryReach d x y := by
    have reach := tr x y
    induction reach with
    | refl => exact .refl
    | tail _ step rest =>
      obtain ⟨i,rfl⟩ := step
      obtain ⟨j,rfl⟩ := e.surjective i
      exact .tail rest ⟨j,.inl (h _ _)⟩
  let L : LabelledOrdinaryCayley V n := ⟨d,ordinary,conn⟩
  have dec := ih L
  unfold HasLabelledKHamiltonDecomp at dec
  apply dec.transport (Equiv.refl _) (Equiv.prodCongr e (Equiv.refl _))
  rintro ⟨i,x⟩
  exact .inl ⟨rfl,h _ _⟩

end Moves

end Alspach8Reg
