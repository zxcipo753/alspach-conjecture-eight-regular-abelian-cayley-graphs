module

public import Alspach8Reg.Strands

@[expose] public section

namespace Alspach8Reg.Insertion

/-- A spanning matching on a fibre. The two caps use the same entrance labels. -/
structure Matching (X : Type) where
  mate : X → X
  twice : Function.Involutive mate
  free : ∀ x, mate x ≠ x

def Cycle (X : Type) (P Q : Matching X) : Prop :=
  ∀ f : X → Bool, (∀ x, f (P.mate x) = f x) → (∀ x, f (Q.mate x) = f x) →
    ∀ x y, f x = f y

/-- The label of each vertex is constant along its entire cut-open lift.
The two endpoint maps take coordinates in the actual end fibres. -/
theorem cap_paths {V X : Type} (P Q : Matching X) (cycle : Cycle X P Q)
    (s : Equiv.Perm X) (enter leave : X → V) (f : V → Bool)
    (paths : ∀ x, f (leave (s x)) = f (enter x))
    (full : ∀ v, ∃ x, f v = f (enter x))
    (left : ∀ x, f (enter (P.mate x)) = f (enter x))
    (right : ∀ z, f (leave (s (Q.mate (s.symm z)))) = f (leave z)) :
    ∀ a b, f a = f b := by
  have h (x) : f (enter (Q.mate x)) = f (enter x) := by
    have g := right (s x)
    rw [Equiv.symm_apply_apply, paths, paths] at g
    exact g
  intro a b
  obtain ⟨x, hx⟩ := full a
  obtain ⟨y, hy⟩ := full b
  exact hx.trans ((cycle (fun z => f (enter z)) left h x y).trans hy.symm)

/-- Each added pair first reverses and then repeats the transverse layer. -/
def copies {U W : Type} (F : U ≃ W) : ℕ → U ≃ W
  | 0 => F
  | n + 1 => ((copies F n).trans F.symm).trans F

theorem odd_copies {U W : Type} (F : U ≃ W) (n : ℕ) : copies F n = F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies, ih]
    ext x
    exact F.apply_symm_apply _

variable {X : Type} {k : ℕ}

/-- Cyclic order given by its successor. -/
def Cyclic (p : Equiv.Perm X) : Prop := ∀ x y, ∃ n : ℕ, p^[n] x = y

def Visits (p : Equiv.Perm X) (mark : X → Prop) (f : X → Bool) (u : X → Bool) : Prop :=
  (∀ x, mark x → u x = f x) ∧ (∀ x, ¬ mark (p x) → u x = u (p x))

theorem visits_unique (p : Equiv.Perm X) (hp : Cyclic p) (m : X → Prop) (hm : ∃ x, m x)
    {f u v : X → Bool} (hu : Visits p m f u) (hv : Visits p m f v) : u = v := by
  obtain ⟨a, ha⟩ := hm
  funext x
  obtain ⟨n, rfl⟩ := hp a x
  induction n with
  | zero => exact (hu.1 a ha).trans (hv.1 a ha).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : m (p (p^[n] a))
    · exact (hu.1 _ h).trans (hv.1 _ h).symm
    · exact (hu.2 _ h).symm.trans (ih.trans (hv.2 _ h))

theorem visits_exist (p : Equiv.Perm X) (hp : Cyclic p) (m : X → Prop) (hm : ∃ x, m x)
    (f : X → Bool) : ∃ u, Visits p m f u := by
  classical
  obtain ⟨a, ha⟩ := hm
  have back (x : X) : ∃ n : ℕ, m (p.symm^[n] x) := by
    obtain ⟨n, rfl⟩ := hp a x
    refine ⟨n, ?_⟩
    have h (k : ℕ) : p.symm^[k] (p^[k] a) = a := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply' p, Function.iterate_succ_apply,
          Equiv.symm_apply_apply, ih]
    rwa [h n]
  let t (x) := Nat.find (back x)
  have first (x) : m (p.symm^[t x] x) := Nat.find_spec (back x)
  have early (x) (n : ℕ) (h : m (p.symm^[n] x)) : t x ≤ n := Nat.find_min' (back x) h
  refine ⟨fun x => f (p.symm^[t x] x), ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [Nat.eq_zero_of_le_zero (early x 0 hx)]
    rfl
  · intro x hx
    have step (n : ℕ) : p.symm^[n + 1] (p x) = p.symm^[n] x := by
      rw [Function.iterate_succ_apply, Equiv.symm_apply_apply]
    have low := first (p x)
    have high := early (p x) (t x + 1) (by rw [step]; exact first x)
    cases h : t (p x) with
    | zero => rw [h] at low; exact (hx low).elim
    | succ n =>
      rw [h, step] at low
      have := early x n low
      have he : n = t x := by omega
      dsimp only
      rw [h, step, he]

/-- At position x the middle edge has the colour of the next entrance.
Every other colour uses the horizontal edge from x to p x on both copies. -/
def Wires (p q : Equiv.Perm X) (col : X → Fin k) (c : Fin k) (l r : X → Bool)
    (uv : (X → Bool) × (X → Bool)) : Prop :=
  (∀ x, col x = c → uv.1 x = l x ∧ uv.2 x = r (q x)) ∧
  (∀ x, col (p x) = c → uv.1 x = uv.2 x) ∧
  ∀ x, col (p x) ≠ c → uv.1 x = uv.1 (p x) ∧ uv.2 x = uv.2 (p x)

theorem across (p q : Equiv.Perm X) (hp : Cyclic p) (col : X → Fin k)
    {c : Fin k} {l r : X → Bool} {uv : (X → Bool) × (X → Bool)}
    (hm : ∃ a, col a = c) (h : Wires p q col c l r uv) : uv.1 = uv.2 := by
  funext x
  have aux (y : X) (d : ℕ) (hy : col (p^[d] (p y)) = c) : uv.1 y = uv.2 y := by
    induction d generalizing y with
    | zero => exact h.2.1 y hy
    | succ d ih =>
      by_cases he : col (p y) = c
      · exact h.2.1 y he
      · rw [Function.iterate_succ_apply] at hy
        exact (h.2.2 y he).1.trans ((ih (p y) hy).trans (h.2.2 y he).2.symm)
  obtain ⟨a, ha⟩ := hm
  obtain ⟨d, hd⟩ := hp (p x) a
  exact aux x d (by rw [hd, ha])

theorem insert_two (p q : Equiv.Perm X) (hp : Cyclic p) (col : X → Fin k)
    (mixed : Function.Surjective col) (c : Fin k) (l r : X → Bool) :
    (∀ x, col x = c → l x = r (q x)) ↔ ∃! uv, Wires p q col c l r uv := by
  let m := fun x => col x = c
  have hm : ∃ x, m x := mixed c
  constructor
  · intro matchEnds
    obtain ⟨u, hu⟩ := visits_exist p hp m hm l
    refine ⟨(u, u), ⟨?_, fun _ _ => rfl, ?_⟩, ?_⟩
    · exact fun x h => ⟨hu.1 x h, (hu.1 x h).trans (matchEnds x h)⟩
    · exact fun x h => ⟨hu.2 x h, hu.2 x h⟩
    · intro v hv
      have hl : Visits p m l v.1 := ⟨fun x h => (hv.1 x h).1, fun x h => (hv.2.2 x h).1⟩
      have e := visits_unique p hp m hm hl hu
      exact Prod.ext e ((across p q hp col hm hv).symm.trans e)
  · rintro ⟨uv, h, _⟩ x hx
    exact (h.1 x hx).1.symm.trans ((congrFun (across p q hp col hm h) x).trans (h.1 x hx).2)

theorem horizontal_count (col : X → Fin k) (p : Equiv.Perm X) (x : X) :
    (Finset.univ.erase (col (p x))).card = k - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

end Alspach8Reg.Insertion

namespace Alspach8Reg

open Insertion

def CappingAndInsertion : Prop :=
  (∀ (V X : Type) (P Q : Matching X), Cycle X P Q →
    ∀ (s : Equiv.Perm X) (enter leave : X → V) (f : V → Bool),
      (∀ x, f (leave (s x)) = f (enter x)) → (∀ v, ∃ x, f v = f (enter x)) →
      (∀ x, f (enter (P.mate x)) = f (enter x)) →
      (∀ z, f (leave (s (Q.mate (s.symm z)))) = f (leave z)) → ∀ a b, f a = f b) ∧
  (∀ (U W : Type) (F : U ≃ W) (n : ℕ), copies F n = F) ∧
  ∀ (X : Type) (k : ℕ) (p q : Equiv.Perm X), Cyclic p →
    ∀ col : X → Fin k, Function.Surjective col →
      (∀ x, (Finset.univ.erase (col (p x))).card = k - 1) ∧
      ∀ c l r, (∀ x, col x = c → l x = r (q x)) ↔ ∃! uv, Wires p q col c l r uv

theorem capping_and_insertion : CappingAndInsertion :=
  ⟨fun _ _ => cap_paths, fun _ _ => odd_copies,
    fun _ _ p q hp col h => ⟨horizontal_count col p, insert_two p q hp col h⟩⟩

end Alspach8Reg
