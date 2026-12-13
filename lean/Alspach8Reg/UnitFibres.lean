module

public import Alspach8Reg.StripTours
public import Alspach8Reg.StackPaths

@[expose] public section

namespace Alspach8Reg.Strip

variable {X V E : Type} {s d : ℕ}

def pull (G : EdgeIdGraph V E) (f : X ≃ V) : EdgeIdGraph X E where
  ends e := (f.symm (G.ends e).1,f.symm (G.ends e).2)
  no_loops e := f.symm.injective.ne (G.no_loops e)

theorem pull_uses {G : EdgeIdGraph V E} {f : X ≃ V} {a b : X} {e : E}
    (h : G.Uses (f a) (f b) e) : (pull G f).Uses a b e := by
  have eq := SameUndirEdge.map f.symm h
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at eq
  exact eq

theorem put_back [Fintype X] [Fintype V] {G : EdgeIdGraph V E} (f : X ≃ V)
    (h : HasEdgeIdKHamiltonDecomp (pull G f) s) : HasEdgeIdKHamiltonDecomp G s := by
  apply h.transport f (Equiv.refl _)
  intro e
  exact .inl ⟨f.apply_symm_apply _,f.apply_symm_apply _⟩

def translation [AddCommGroup X] (a : X) : Equiv.Perm X where
  toFun x := x + a
  invFun x := x - a
  left_inv _ := add_sub_cancel_right _ _
  right_inv _ := sub_add_cancel _ _

variable [AddCommGroup X] [Fintype X]

omit [Fintype X] in
theorem translation_one {a : X} (gen : Generates a) : SingleOrbit (translation a) := by
  intro f hf x y
  obtain ⟨i,hi⟩ := gen (y-x)
  have walk (n : ℕ) : f (x + n • a) = f x := by
    induction n with
    | zero => rw [zero_smul,add_zero]
    | succ n ih =>
      rw [succ_nsmul,← add_assoc]
      exact (hf _).trans ih
  have eq : x + i.val • a = y := by
    change x + orbit a i = y
    rw [hi,add_comm,sub_add_cancel]
  exact (walk i.val).symm.trans (congrArg f eq)

variable [DecidableEq X]

omit [Fintype X] in
theorem from_paths (a z : Fin s → X) (ord : ∀ i, a i + a i ≠ 0)
    (gen : ∀ i, Generates (a i))
    (sep : ∀ i j, i ≠ j → Disjoint (Paths.path (z i) (a i)) (Paths.path (z j) (a j))) :
    ∃ P : Family X s, ∀ i, P.step i = translation (a i) := by
  let u (i : Fin s) : Fin 3 → X := ![z i,z i+a i,z i+a i+a i]
  have mem (i : Fin s) (l : Fin 3) : u i l ∈ Paths.path (z i) (a i) := by
    fin_cases l <;> simp [Paths.path,u]
  have inj (i) : Function.Injective (u i) := by
    have ne := ordinary_ne_zero (ord i)
    have l : z i ≠ z i + a i := fun h => ne (add_left_cancel (h.symm.trans (add_zero _).symm))
    have r : z i+a i ≠ z i+a i+a i :=
      fun h => ne (add_left_cancel (h.symm.trans (add_zero _).symm))
    have both : z i ≠ z i+a i+a i := by
      rw [add_assoc]
      exact fun h => ord i (add_left_cancel (h.symm.trans (add_zero _).symm))
    intro x y he
    fin_cases x <;> fin_cases y
    · rfl
    · exact (l he).elim
    · exact (both he).elim
    · exact (l he.symm).elim
    · rfl
    · exact (r he).elim
    · exact (both he.symm).elim
    · exact (r he.symm).elim
    · rfl
  have apart : Separate u := by
    rintro ⟨i,l⟩ ⟨j,t⟩ (h : u i l = u j t)
    by_cases same : i = j
    · subst j
      exact Prod.ext rfl (inj _ h)
    exact (Finset.disjoint_left.mp (sep _ _ same) (mem i l) (h.symm ▸ mem j t)).elim
  exact ⟨⟨u,apart,fun i => translation (a i),fun _ => rfl,fun _ => rfl,
    fun i => translation_one (gen i)⟩,fun _ => rfl⟩

omit [AddCommGroup X] in
/-- The vertex map and edge slots fix the labelling before any switch.
A backward stored copy of an edge is allowed in either input. -/
theorem transport_stack [Fintype V] [Fintype E] (P : Family X s) (φ : Equiv.Perm X)
    (one : SingleOrbit φ) (hd : 0 < d) (even : d % 2 = 0)
    (G : EdgeIdGraph V E) (hn : 2 ≤ Fintype.card V) (f : Cell X d ≃ V)
    (e : Fin (s+1) × Cell X d ≃ E)
    (rim : ∀ x, G.Uses (f x) (f (exterior φ d x)) (e (0,x)))
    (rib : ∀ i x, G.Uses (f x) (f (P.vertical d i x)) (e (i.succ,x))) :
    HasEdgeIdKHamiltonDecomp G (s+1) := by
  apply put_back f
  have size : 2 ≤ Fintype.card (Cell X d) := hn.trans_eq (Fintype.card_congr f).symm
  exact P.decompose φ one hd even (pull G f) size e
    (fun x => pull_uses (rim x)) (fun i x => pull_uses (rib i x))

end Alspach8Reg.Strip
