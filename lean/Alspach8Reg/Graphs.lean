module

public import Mathlib

@[expose] public section

namespace Alspach8Reg

def cycNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

def SameUndirEdge {V : Type*} (u v a b : V) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

structure IsSimpleHamiltonCycle {V : Type*} [Fintype V]
    (adj : V → V → Prop) (cyc : Fin (Fintype.card V) → V) : Prop where
  card_ge_three : 3 ≤ Fintype.card V
  bijective : Function.Bijective cyc
  step_adj : ∀ i : Fin (Fintype.card V),
    adj (cyc i) (cyc (cycNext (Nat.lt_of_lt_of_le (by decide : 0 < 3) card_ge_three) i))

def HasSimpleKHamiltonDecomp {V : Type*} [Fintype V] (adj : V → V → Prop) (k : ℕ) : Prop :=
  ∃ (h : 3 ≤ Fintype.card V) (cyc : Fin k → Fin (Fintype.card V) → V),
    (∀ c, IsSimpleHamiltonCycle adj (cyc c)) ∧
    (∀ c d, c ≠ d → ∀ i j,
      ¬ SameUndirEdge (cyc c i) (cyc c (cycNext (by omega) i))
        (cyc d j) (cyc d (cycNext (by omega) j))) ∧
    ∀ u v, adj u v → ∃ c i, SameUndirEdge u v (cyc c i) (cyc c (cycNext (by omega) i))

structure EdgeIdGraph (V E : Type*) where
  ends : E → V × V
  no_loops : ∀ e, (ends e).1 ≠ (ends e).2

namespace EdgeIdGraph

variable {V E W F : Type*} (G : EdgeIdGraph V E)

def Uses (u v : V) (e : E) : Prop :=
  SameUndirEdge u v (G.ends e).1 (G.ends e).2

def Adj (u v : V) : Prop := ∃ e, G.Uses u v e

def IsSimple : Prop := ∀ e f, G.Uses (G.ends e).1 (G.ends e).2 f → e = f

def box (H : EdgeIdGraph W F) : EdgeIdGraph (V × W) ((E × W) ⊕ (V × F)) where
  ends
    | .inl (e, w) => (((G.ends e).1, w), ((G.ends e).2, w))
    | .inr (v, f) => ((v, (H.ends f).1), (v, (H.ends f).2))
  no_loops := by
    rintro (⟨e, w⟩ | ⟨v, f⟩) h
    · exact G.no_loops e (congrArg Prod.fst h)
    · exact H.no_loops f (congrArg Prod.snd h)

end EdgeIdGraph

/-- Edge IDs distinguish parallel copies, including the two edges in a digon. -/
def HasEdgeIdKHamiltonDecomp {V E : Type*} [Fintype V] (G : EdgeIdGraph V E) (k : ℕ) : Prop :=
  ∃ (h : 2 ≤ Fintype.card V) (verts : Fin k → Fin (Fintype.card V) → V)
    (edges : Fin k → Fin (Fintype.card V) → E),
    (∀ c, Function.Bijective (verts c)) ∧
    Function.Bijective (fun p : Fin k × Fin (Fintype.card V) => edges p.1 p.2) ∧
    ∀ c i, G.Uses (verts c i) (verts c (cycNext (by omega) i)) (edges c i)

section Cayley

variable {A : Type} [AddCommGroup A] {d k : ℕ}

def CayleyAdj (gens : Fin d → A) (u v : A) : Prop :=
  ∃ i, u + gens i = v

abbrev CayleyReach (gens : Fin d → A) := Relation.ReflTransGen (CayleyAdj gens)

def OrdinaryAdj (dirs : Fin k → A) (u v : A) : Prop :=
  ∃ i, u + dirs i = v ∨ v + dirs i = u

abbrev OrdinaryReach (dirs : Fin k → A) := Relation.ReflTransGen (OrdinaryAdj dirs)

structure SimpleCayley (A : Type) [AddCommGroup A] (d : ℕ) where
  gens : Fin d → A
  gens_ne_zero : ∀ i, gens i ≠ 0
  gens_inj : Function.Injective gens
  gens_neg_closed : ∀ i, ∃ j, -gens i = gens j
  connected : ∀ x y : A, CayleyReach gens x y

abbrev EightRegCayley (A : Type) [AddCommGroup A] := SimpleCayley A 8

def HasFourHamiltonDecomp (A : Type) [AddCommGroup A] [Fintype A] (S : EightRegCayley A) :=
  HasSimpleKHamiltonDecomp (CayleyAdj S.gens) 4

structure LabelledOrdinaryCayley (A : Type) [AddCommGroup A] (k : ℕ) where
  dirs : Fin k → A
  dirs_not_two_torsion : ∀ i, dirs i + dirs i ≠ 0
  connected : ∀ x y : A, OrdinaryReach dirs x y

theorem ordinary_ne_zero {x : A} (h : x + x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h (zero_add _)

/-- The extra proof argument is inferred for a projection from an ordinary list. -/
def labelledEdgeGraph (A : Type) [AddCommGroup A] {k : ℕ} (dirs : Fin k → A)
    (ho : ∀ i, dirs i + dirs i ≠ 0 := by exact LabelledOrdinaryCayley.dirs_not_two_torsion _) :
    EdgeIdGraph A (Fin k × A) where
  ends p := (p.2, p.2 + dirs p.1)
  no_loops p h := ordinary_ne_zero (ho p.1) (add_left_cancel ((show p.2 + dirs p.1 = p.2 from
    h.symm).trans (add_zero p.2).symm))

def HasLabelledKHamiltonDecomp (A : Type) [AddCommGroup A] [Fintype A] (k : ℕ)
    (L : LabelledOrdinaryCayley A k) : Prop :=
  HasEdgeIdKHamiltonDecomp (labelledEdgeGraph A L.dirs) k

def Coincident (x y : A) : Prop := x = y ∨ x = -y

def DistinctDirections (d : Fin k → A) : Prop :=
  ∀ i j, Coincident (d i) (d j) → i = j

end Cayley

section Cardinality

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem bijective_of_injection (f : X → Y) :
    Function.Injective f ∧ Fintype.card X = Fintype.card Y → Function.Bijective f := by
  rintro ⟨hi, hc⟩
  let e := Fintype.equivOfCardEq hc
  have onto : Function.Surjective (e.symm ∘ f) :=
    Finite.injective_iff_surjective.mp (e.symm.injective.comp hi)
  refine ⟨hi, fun y => ?_⟩
  obtain ⟨x, hx⟩ := onto (e.symm y)
  exact ⟨x, e.symm.injective hx⟩

theorem bijective_of_surjection (f : X → Y) :
    Function.Surjective f ∧ Fintype.card X = Fintype.card Y → Function.Bijective f := by
  rintro ⟨hs, hc⟩
  let e := Fintype.equivOfCardEq hc
  have inj : Function.Injective (e.symm ∘ f) :=
    Finite.injective_iff_surjective.mpr (e.symm.surjective.comp hs)
  exact ⟨fun _ _ h => inj (congrArg e.symm h), hs⟩

end Cardinality

theorem biUnion_add {I X : Type} [DecidableEq I] [DecidableEq X] (i : I)
    (s : Finset I) (f : I → Finset X) :
    (insert i s).biUnion f = f i ∪ s.biUnion f := by
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_insert,Finset.mem_union]
  constructor
  · rintro ⟨j,h | h,hx⟩
    · subst j; exact .inl hx
    · exact .inr ⟨j,h,hx⟩
  · rintro (h | ⟨j,h,hx⟩)
    · exact ⟨i,.inl rfl,h⟩
    · exact ⟨j,.inr h,hx⟩

end Alspach8Reg
