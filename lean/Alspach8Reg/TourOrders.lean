module

public import Alspach8Reg.CommutingMoves
public import Alspach8Reg.GridExtension

@[expose] public section

namespace Alspach8Reg

namespace Moves

variable {V I J : Type} [Fintype V] {r s : ℕ}

theorem join (D : Moves V I) (E : Moves V J)
    (left : HasEdgeIdKHamiltonDecomp D.graph r) (right : HasEdgeIdKHamiltonDecomp E.graph s) :
    HasEdgeIdKHamiltonDecomp (D.union E).graph (r + s) := by
  obtain ⟨hn,t,f,ht,hf,ft⟩ := left
  obtain ⟨_,u,g,hu,hg,gu⟩ := right
  let e := colourSplit r s
  let v := Sum.elim t u
  let w : Fin r ⊕ Fin s → Fin (Fintype.card V) → (I ⊕ J) × V :=
    Sum.elim (fun c i => (.inl (f c i).1,(f c i).2)) (fun c i => (.inr (g c i).1,(g c i).2))
  refine ⟨hn,fun c => v (e c),fun c => w (e c),?_,⟨?_,?_⟩,?_⟩
  · intro c
    dsimp only
    cases e c with
    | inl c => exact ht c
    | inr c => exact hu c
  · rintro ⟨a,i⟩ ⟨b,j⟩ h
    suffices eq : (e a,i) = (e b,j) from
      Prod.ext (e.injective (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
    change w (e a) i = w (e b) j at h
    generalize e a = c, e b = d at h ⊢
    cases c with
    | inl a =>
      cases d with
      | inl b =>
        simp [w] at h
        have eq : (a,i) = (b,j) := hf.1 (Prod.ext h.1 h.2)
        exact Prod.ext (congrArg Sum.inl (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
      | inr b => simp [w] at h
    | inr a =>
      cases d with
      | inl b => simp [w] at h
      | inr b =>
        simp [w] at h
        have eq : (a,i) = (b,j) := hg.1 (Prod.ext h.1 h.2)
        exact Prod.ext (congrArg Sum.inr (Prod.mk.inj eq).1) (Prod.mk.inj eq).2
  · rintro ⟨a | b,z⟩
    · obtain ⟨⟨c,i⟩,he⟩ := hf.2 (a,z)
      refine ⟨(e.symm (.inl c),i),?_⟩
      change w (e (e.symm (.inl c))) i = _
      rw [Equiv.apply_symm_apply]
      exact congrArg (fun p : I × V => ((Sum.inl p.1 : I ⊕ J),p.2)) he
    · obtain ⟨⟨c,i⟩,he⟩ := hg.2 (b,z)
      refine ⟨(e.symm (.inr c),i),?_⟩
      change w (e (e.symm (.inr c))) i = _
      rw [Equiv.apply_symm_apply]
      exact congrArg (fun p : J × V => ((Sum.inr p.1 : I ⊕ J),p.2)) he
  · intro c i
    dsimp only
    cases e c with
    | inl c => exact ft c i
    | inr c => exact gu c i

theorem rename (D : Moves V I) (E : Moves V J) (e : I ≃ J) (h : ∀ i x, D.go i x = E.go (e i) x)
    (dec : HasEdgeIdKHamiltonDecomp D.graph r) : HasEdgeIdKHamiltonDecomp E.graph r := by
  apply dec.transport (Equiv.refl _) (Equiv.prodCongr e (Equiv.refl _))
  exact fun z => .inl ⟨rfl,h z.1 z.2⟩

end Moves

variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q] [Fintype Q] {x : A}
  {π : Projection x Q}

structure Inner (x : A) where
  dir : A
  ordinary : dir + dir ≠ 0
  inside : InCycle x dir
  generates : InCycle dir x

structure Ride (π : Projection x Q) where
  length : 3 ≤ Fintype.card Q
  order : Fin (Fintype.card Q) ≃ Q
  jump : Fin (Fintype.card Q) → A
  follows : ∀ j, order j + π.map (jump j) = order (Grid.succH j)

namespace Ride

variable (R : Ride π)

def time (v : A) := R.order.symm (π.map v)
def go (v : A) := v + R.jump (R.time v)

theorem after (v : A) : R.time (R.go v) = Grid.succH (R.time v) := by
  have source : R.order (R.time v) = π.map v := R.order.apply_symm_apply _
  apply R.order.injective
  change R.order (R.order.symm (π.map (v + R.jump (R.time v)))) = _
  rw [Equiv.apply_symm_apply,map_add,← R.follows,source]

theorem regular (v : A) : R.go v ≠ v := fun h =>
  cycNext_ne (by have := R.length; omega) (R.time v)
    ((congrArg R.time h).symm.trans (R.after v))

theorem twice (v : A) : R.go (R.go v) ≠ v := by
  intro h
  have g := congrArg R.time h
  rw [R.after,R.after] at g
  exact cycNext_twice_ne R.length (R.time v) g

theorem shift (v y : A) (h : InCycle x y) : R.go (v + y) = R.go v + y := by
  have eq : R.time (v + y) = R.time v := by
    unfold time
    rw [map_add,(π.zero _).mpr h,add_zero]
  unfold go
  rw [eq,add_right_comm]

theorem reaches_column (u v : A) : ∃ n : ℕ, π.map (R.go^[n] u) = π.map v := by
  have h (n : ℕ) : R.time (R.go^[n] u) = (Grid.circle (Fintype.card Q))^[n] (R.time u) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rewrite [Function.iterate_succ_apply',R.after,ih,Function.iterate_succ_apply']
      rfl
  obtain ⟨n,hn⟩ := Grid.circle_cyclic (R.time u) (R.time v)
  exact ⟨n,R.order.symm.injective ((h n).trans hn)⟩

end Ride

def lanes {a b : ℕ} (U : Fin a → Inner x) (R : Fin b → Ride π) :
    Moves A (Fin a ⊕ Fin b) :=
  Moves.union
    ⟨fun i v => v + (U i).dir,fun i v h =>
      ordinary_ne_zero (U i).ordinary (add_left_cancel (h.trans (add_zero v).symm))⟩
    ⟨fun j => (R j).go,fun j v => (R j).regular v⟩

end Alspach8Reg
