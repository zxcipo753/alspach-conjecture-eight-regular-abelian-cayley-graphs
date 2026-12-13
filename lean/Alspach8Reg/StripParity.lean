module

public import Alspach8Reg.Strands
public import Alspach8Reg.Factors

@[expose] public section

namespace Alspach8Reg.Strip

open Strands

variable {I X : Type} {u : I → Fin 3 → X}

/-- The contribution of a terminal to the size of the intersection of
two unions of connected components. -/
def mark (a b : Bool) : ℕ := if a && b then 1 else 0

def count (r s : Row) : ℕ := mark r.1 s.1 + mark r.2.1 s.2.1 + mark r.2.2 s.2.2

def compareRows (r s : Row) : Row :=
  (decide (r.1 = s.1),decide (r.2.1 = s.2.1),decide (r.2.2 = s.2.2))

theorem old_pair (b : Bool) {r s t v : Row} (a : pair b r s) (g : pair b t v) :
    pair b (compareRows r t) (compareRows s v) ∧
    (count r t + count s v) % 2 = 0 := by
  cases b <;> simp only [pair, Bool.false_eq_true, ↓reduceIte] at a g ⊢ <;>
    unfold compareRows count <;> rw [a.1,a.2.1,a.2.2,g.1,g.2.1,g.2.2] <;>
      exact ⟨⟨rfl,rfl,rfl⟩,by omega⟩

/-- Two failed reconnections force a nonconstant label on the old
connection. There are only six independent bits in the two pairings. -/
theorem new_pair {r s t v : Row} (a : pair false r s) (g : pair true t v)
    (parity : (count r t + count s v) % 2 = 0) :
    r = s ∨ t = v ∨
      (compareRows r t = compareRows s v ∧
        ¬ ((compareRows r t).1 = (compareRows r t).2.1 ∧
          (compareRows r t).1 = (compareRows r t).2.2)) := by
  have table : ∀ a b c d e f : Bool,
      let r : Row := (a,a,c)
      let s : Row := (c,b,b)
      let t : Row := (d,f,f)
      let v : Row := (e,e,d)
      (count r t + count s v) % 2 = 0 → r = s ∨ t = v ∨
        (compareRows r t = compareRows s v ∧
          ¬ ((compareRows r t).1 = (compareRows r t).2.1 ∧
            (compareRows r t).1 = (compareRows r t).2.2)) := by decide
  rcases r with ⟨r₁,r₂,r₃⟩
  rcases s with ⟨s₁,s₂,s₃⟩
  rcases t with ⟨t₁,t₂,t₃⟩
  rcases v with ⟨v₁,v₂,v₃⟩
  change r₁ = r₂ ∧ s₂ = s₃ ∧ r₃ = s₁ at a
  change t₂ = t₃ ∧ v₁ = v₂ ∧ t₁ = v₃ at g
  obtain ⟨rfl,rfl,rfl⟩ := a
  obtain ⟨rfl,rfl,rfl⟩ := g
  exact table _ _ _ _ _ _ parity

def row (u : I → Fin 3 → X) (i : I) (f : X → Bool) : Row := (f (u i 0),f (u i 1),f (u i 2))

def piece [DecidableEq X] (u : I → Fin 3 → X) (i : I) : Finset X :=
  {u i 0,u i 1,u i 2}

def Separate (u : I → Fin 3 → X) : Prop :=
  Function.Injective (fun p : I × Fin 3 => u p.1 p.2)

variable [DecidableEq X]

theorem in_piece {x : X} {i : I} : x ∈ piece u i ↔ ∃ j, u i j = x := by
  simp only [piece,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  · rintro ⟨j,rfl⟩
    fin_cases j <;> simp

theorem apart (sep : Separate u) {i j : I} (ne : i ≠ j) : Disjoint (piece u i) (piece u j) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨a,rfl⟩ := in_piece.mp hx
  obtain ⟨b,eq⟩ := in_piece.mp hy
  have h : (j,b) = (i,a) := sep eq
  exact ne (congrArg Prod.fst h).symm

def Permitted (φ : Equiv.Perm X) (u : I → Fin 3 → X) (s : Finset I)
    (b : I → Bool) (f : X → Bool) : Prop :=
  (∀ i ∈ s, pair (b i) (row u i f) (row u i (f ∘ φ))) ∧
  ∀ x ∉ s.biUnion (piece u), f x = f (φ x)

def Complete (φ : Equiv.Perm X) (u : I → Fin 3 → X) (s : Finset I) (b : I → Bool) : Prop :=
  ∀ f, Permitted φ u s b f → ∀ x y, f x = f y

theorem piece_sum (sep : Separate u) (φ : Equiv.Perm X) (f g : X → Bool) (i : I) :
    ∑ x ∈ piece u i, (mark (f x) (g x) + mark (f (φ x)) (g (φ x))) =
      count (row u i f) (row u i g) + count (row u i (f ∘ φ)) (row u i (g ∘ φ)) := by
  have ne (a b : Fin 3) (h : a ≠ b) : u i a ≠ u i b :=
    fun he => h (congrArg Prod.snd (show (i,a) = (i,b) from sep he))
  rw [piece,Finset.sum_insert (by simp [ne 0 1 (by decide),ne 0 2 (by decide)]),
    Finset.sum_insert (by simp [ne 1 2 (by decide)]),Finset.sum_singleton]
  unfold count row
  simp only [Function.comp_apply]
  omega

theorem parity_at [Fintype X] [DecidableEq I] (sep : Separate u)
    (φ : Equiv.Perm X) (f g : X → Bool) (s : Finset I) (i : I) (fresh : i ∉ s)
    (old : ∀ j ∈ s, ∃ b, pair b (row u j f) (row u j (f ∘ φ)) ∧
      pair b (row u j g) (row u j (g ∘ φ)))
    (away : ∀ x ∉ (insert i s).biUnion (piece u), f x = f (φ x) ∧ g x = g (φ x)) :
    (count (row u i f) (row u i g) + count (row u i (f ∘ φ)) (row u i (g ∘ φ))) % 2 = 0 := by
  let cost (x : X) := mark (f x) (g x) + mark (f (φ x)) (g (φ x))
  have even (T : Finset X) (h : ∀ x ∈ T, cost x % 2 = 0) :
      (∑ x ∈ T, cost x) % 2 = 0 := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      rw [Finset.sum_insert hx]
      have := h x (Finset.mem_insert_self _ _)
      have := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
      omega
  have before (t : Finset I) (sub : t ⊆ s) : (∑ x ∈ t.biUnion (piece u), cost x) % 2 = 0 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih =>
      have rest := ih (fun _ h => sub (Finset.mem_insert_of_mem h))
      have dis : Disjoint (piece u j) (t.biUnion (piece u)) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        obtain ⟨l,hl,he⟩ := Finset.mem_biUnion.mp hy
        exact Finset.disjoint_left.mp (apart sep (show j ≠ l from fun e => hj (e.symm ▸ hl))) hx he
      obtain ⟨b,hf,hg⟩ := old j (sub (Finset.mem_insert_self _ _))
      have h := (old_pair b hf hg).2
      rw [← piece_sum sep φ f g j] at h
      rw [biUnion_add, Finset.sum_union dis]
      change (∑ x ∈ piece u j, cost x) % 2 = 0 at h
      omega
  have dis : Disjoint (piece u i) (s.biUnion (piece u)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (apart sep (show i ≠ j from fun e => fresh (e.symm ▸ hj))) hx he
  let B := (insert i s).biUnion (piece u)
  have free := even (Finset.univ \ B) (by
    intro x hx
    obtain ⟨a,b⟩ := away x (Finset.mem_sdiff.mp hx).2
    unfold cost
    rw [a,b]
    omega)
  have total : (∑ x, cost x) % 2 = 0 := by
    unfold cost
    rw [Finset.sum_add_distrib,Equiv.sum_comp φ (fun x => mark (f x) (g x))]
    omega
  have disjoint : Disjoint (Finset.univ \ B) B := by
    rw [Finset.disjoint_left]
    exact fun _ h => (Finset.mem_sdiff.mp h).2
  have full : (Finset.univ \ B) ∪ B = Finset.univ := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ]
    tauto
  have splitCost : (∑ x ∈ (Finset.univ \ B) ∪ B, cost x) =
      (∑ x ∈ Finset.univ \ B, cost x) + ∑ x ∈ B, cost x := Finset.sum_union disjoint
  rw [full] at splitCost
  rw [splitCost] at total
  have block : (∑ x ∈ B, cost x) = (∑ x ∈ piece u i, cost x) + ∑ x ∈ s.biUnion (piece u), cost x := by
    unfold B
    rw [biUnion_add,Finset.sum_union dis]
  rw [block] at total
  have := before s (fun _ h => h)
  rw [← piece_sum sep φ f g i]
  change (∑ x ∈ piece u i, cost x) % 2 = 0
  omega

end Alspach8Reg.Strip
