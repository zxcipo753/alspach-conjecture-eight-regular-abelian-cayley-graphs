module

public import Alspach8Reg.StripParity

@[expose] public section

namespace Alspach8Reg.Strip

open Strands

variable {I X : Type} [DecidableEq X] [DecidableEq I]
  {u : I → Fin 3 → X} {s : Finset I} {φ : Equiv.Perm X} {b : I → Bool}

def setSide (b : I → Bool) (i : I) (v : Bool) (j : I) := if j = i then v else b j

theorem restore {f : X → Bool} {i : I}
    (old : ∀ j ∈ s, pair (b j) (row u j f) (row u j (f ∘ φ)))
    (other : ∀ x ∉ (insert i s).biUnion (piece u), f x = f (φ x))
    (same : row u i f = row u i (f ∘ φ)) : Permitted φ u s b f := by
  refine ⟨old,?_⟩
  intro x hx
  by_cases h : x ∈ piece u i
  · obtain ⟨j,rfl⟩ := in_piece.mp h
    have equal := Prod.mk.inj (show (f (u i 0),f (u i 1),f (u i 2)) =
      (f (φ (u i 0)),f (φ (u i 1)),f (φ (u i 2))) from same)
    fin_cases j
    · exact equal.1
    · exact (Prod.mk.inj equal.2).1
    · exact (Prod.mk.inj equal.2).2
  · exact other x (by rw [biUnion_add]; exact fun a => (Finset.mem_union.mp a).elim h hx)

theorem previous {f : X → Bool} {i : I} (fresh : i ∉ s) {v : Bool}
    (ok : Permitted φ u (insert i s) (setSide b i v) f) (j : I) (hj : j ∈ s) :
    pair (b j) (row u j f) (row u j (f ∘ φ)) := by
  have h := ok.1 j (Finset.mem_insert_of_mem hj)
  simpa only [setSide, show j ≠ i from fun e => fresh (e ▸ hj), ↓reduceIte] using h

theorem extend [Fintype X] (sep : Separate u) (ready : Complete φ u s b) (i : I) (fresh : i ∉ s) :
    ∃ v, Complete φ u (insert i s) (setSide b i v) := by
  classical
  by_contra bad
  have fail (v : Bool) : ¬ Complete φ u (insert i s) (setSide b i v) :=
    fun h => bad ⟨v,h⟩
  have witness (v : Bool) : ∃ f, Permitted φ u (insert i s) (setSide b i v) f ∧
      row u i f ≠ row u i (f ∘ φ) := by
    by_contra no
    apply fail v
    intro f good
    have eq : row u i f = row u i (f ∘ φ) := Classical.byContradiction fun h => no ⟨f,good,h⟩
    exact ready f (restore (previous fresh good) good.2 eq)
  obtain ⟨f,hf,df⟩ := witness false
  obtain ⟨g,hg,dg⟩ := witness true
  have a := hf.1 i (Finset.mem_insert_self _ _)
  have z := hg.1 i (Finset.mem_insert_self _ _)
  simp only [setSide, ↓reduceIte] at a z
  have par := parity_at sep φ f g s i fresh
    (fun j hj => ⟨b j,previous fresh hf j hj,previous fresh hg j hj⟩)
    (fun x hx => ⟨hf.2 x hx,hg.2 x hx⟩)
  obtain ⟨same,diff⟩ := ((new_pair a z par).resolve_left df).resolve_left dg
  let h (x : X) := decide (f x = g x)
  have legal : Permitted φ u s b h := by
    refine restore (i := i) ?_ ?_ same
    · intro j hj
      exact (old_pair (b j) (previous fresh hf j hj) (previous fresh hg j hj)).1
    · intro x hx
      unfold h
      rw [hf.2 x hx,hg.2 x hx]
  exact diff ⟨ready h legal (u i 0) (u i 1),ready h legal (u i 0) (u i 2)⟩

omit [DecidableEq I] in
theorem choices [Fintype X] (sep : Separate u) (one : SingleOrbit φ) (T : Finset I) :
    ∃ b, Complete φ u T b := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => false,?_⟩
    intro f h x y
    let z (v : X) : ℤ := if f v then 1 else 0
    have eq := one z (by intro v; unfold z; rw [← h.2 v (by simp)]) x y
    unfold z at eq
    by_cases hx : f x = true <;> by_cases hy : f y = true <;> simp_all
  | @insert i s fresh ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨v,hv⟩ := extend sep hb i fresh
    exact ⟨_,hv⟩

def side (b : Bool) (j : ℕ) := if j % 2 = 0 then b else !b

theorem alternate_side (b : Bool) (j : ℕ) : side b (j+1) ≠ side b j := by
  unfold side
  cases b <;> split_ifs <;> first | decide | omega

def Flat (a : Bool) : Row := (a,a,a)

def boundary (b : Bool) (n : ℕ) : Boundary := if n % 2 = 0 then pair b else cap b

theorem flat_cap (b a : Bool) : cap b (Flat a) (Flat a) := by
  cases b <;> exact ⟨rfl,rfl,rfl⟩

end Alspach8Reg.Strip
