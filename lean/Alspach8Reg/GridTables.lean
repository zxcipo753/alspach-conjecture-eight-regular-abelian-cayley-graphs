module

public import Alspach8Reg.CollisionGrid

@[expose] public section

namespace Alspach8Reg.Grid

/-- Four short arrays, packed into base-100 digits, least significant first.
The inverse arrays certify that no vertex or edge ID is repeated. -/
structure Table where
  vertices : ℕ
  positions : ℕ
  edges : ℕ
  slots : ℕ

def digit (x i : ℕ) := (x / 100 ^ i) % 100

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => every p n && p n

theorem every_at {p : ℕ → Bool} {n : ℕ} (h : every p n = true) (i : Fin n) :
    p i.val = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    by_cases lt : i.val < n
    · exact ih h.1 ⟨i.val, lt⟩
    · rw [show i.val = n by omega]; exact h.2

variable {m w : ℕ} (hm : 2 ≤ m) (hw : 3 ≤ w)

def unpack (z : ℕ) : Cell m w :=
  (⟨(z / w) % m, Nat.mod_lt _ (by omega)⟩, ⟨z % w, Nat.mod_lt _ (by omega)⟩)

def pack (z : Cell m w) := z.1.val * w + z.2.val

def Table.vertex (t : Table) (c i : ℕ) : Cell m w :=
  unpack hm hw (digit t.vertices (c * (m * w) + i))

def Table.edge (t : Table) (c i : ℕ) : Fin 3 × Cell m w :=
  let z := digit t.edges (c * (m * w) + i)
  (⟨(z / (m * w)) % 3, Nat.mod_lt _ (by decide)⟩, unpack hm hw z)

/-- The closing index is computed with the same modular successor as
every interior step. Both inverse entries are checked before the endpoints.
An injective map between the finite index sets is enough since the sizes
are fixed by the period and width. -/
def Table.test (t : Table) (φ : Fin w → Fin w) : Bool :=
  every (fun c => every (fun i =>
    let u := t.vertex hm hw c i
    let v := t.vertex hm hw c ((i + 1) % (m * w))
    let e := t.edge hm hw c i
    let z := advance hm hw φ e.1 e.2
    ((digit t.positions (c * (m * w) + pack u) == i) &&
    (digit t.slots (e.1.val * (m * w) + pack e.2) == c * (m * w) + i)) &&
    ((u == e.2 && v == z) || (u == z && v == e.2))) (m * w)) 3

def Table.Rows (t : Table) (φ : Fin w → Fin w) : Prop :=
  let v (c : Fin 3) (i : Fin (m*w)) := t.vertex hm hw c.val i.val
  let e (c : Fin 3) (i : Fin (m*w)) := t.edge hm hw c.val i.val
  (∀ c, Function.Bijective (v c)) ∧
  Function.Bijective (fun z : Fin 3 × Fin (m*w) => e z.1 z.2) ∧
  ∀ c i, (graph hm hw φ).Uses (v c i) (v c (cycNext (Nat.mul_pos (by omega) (by omega)) i)) (e c i)

theorem Table.rows (t : Table) (φ : Fin w → Fin w) (check : t.test hm hw φ = true) :
    t.Rows hm hw φ := by
  let n := m * w
  have size : n = Fintype.card (Cell m w) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hn : 2 ≤ n := le_trans (by decide : 2 ≤ 2 * 3) (Nat.mul_le_mul hm hw)
  let v (c : Fin 3) (i : Fin n) := t.vertex hm hw c.val i.val
  let e (c : Fin 3) (i : Fin n) := t.edge hm hw c.val i.val
  have row (c : Fin 3) (i : Fin n) :
      digit t.positions (c.val * n + pack (v c i)) = i.val ∧
      digit t.slots ((e c i).1.val * n + pack (e c i).2) = c.val * n + i.val ∧
      (graph hm hw φ).Uses (v c i) (v c (cycNext (by omega) i)) (e c i) := by
    unfold Table.test at check
    have h := every_at (every_at check c) i
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  change (∀ c, Function.Bijective (v c)) ∧
    Function.Bijective (fun z : Fin 3 × Fin n => e z.1 z.2) ∧ _
  refine ⟨?_,?_,fun c i => (row c i).2.2⟩
  · intro c
    apply bijective_of_injection _
    refine ⟨?_, (Fintype.card_fin n).trans size⟩
    intro i j h
    have eq := (row c i).1
    rw [h, (row c j).1] at eq
    exact Fin.ext eq.symm
  · apply bijective_of_injection _
    refine ⟨?_, by rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin n, size]⟩
    rintro ⟨a, i⟩ ⟨b, j⟩ (h : e a i = e b j)
    have eq := (row a i).2.1
    rw [h, (row b j).2.1] at eq
    have ge (x y : Fin 3) (u z : Fin n) (he : x.val * n + u.val = y.val * n + z.val) :
        x.val ≤ y.val := by
      by_contra! g
      have l := Nat.mul_le_mul_right n (show y.val + 1 ≤ x.val by omega)
      rw [Nat.succ_mul] at l
      omega
    have ab := Fin.ext (le_antisymm (ge a b i j eq.symm) (ge b a j i eq))
    subst b
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel eq.symm))

theorem Table.correct (t : Table) (φ : Fin w → Fin w) (check : t.test hm hw φ = true) :
    HasEdgeIdKHamiltonDecomp (graph hm hw φ) 3 := by
  obtain ⟨v,e,h⟩ := t.rows hm hw φ check
  exact labelled_of_tours (k := 3) (by simp [Cell] : m*w = Fintype.card (Cell m w))
    (le_trans (by decide : 2 ≤ 2*3) (Nat.mul_le_mul hm hw))
    (fun c i => t.vertex hm hw c.val i.val) (fun c i => t.edge hm hw c.val i.val) v e h

end Alspach8Reg.Grid
