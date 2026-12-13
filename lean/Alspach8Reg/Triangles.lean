module

public import Alspach8Reg.CollisionGrid

@[expose] public section

namespace Alspach8Reg.Grid

namespace Triangle

theorem phases (m : ℕ) (hm : 2 ≤ m) (a b : Fin 3) :
    ∃ f : ℕ → Fin 3, f 0 = a ∧ f m = b ∧ ∀ i < m, f i ≠ f (i + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
  clear hm
  induction d generalizing b with
  | zero =>
    obtain ⟨z, az, zb⟩ :=
      (by decide : ∀ x y : Fin 3, ∃ z, x ≠ z ∧ z ≠ y) a b
    refine ⟨fun i => if i = 0 then a else if i = 1 then z else b, rfl, rfl, ?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact az
    · exact zb
  | succ d ih =>
    obtain ⟨z, zb⟩ := (by decide : ∀ y : Fin 3, ∃ z, z ≠ y) b
    obtain ⟨f, start, finish, step⟩ := ih z
    refine ⟨fun i => if i ≤ d + 2 then f i else b, ?_, ?_, ?_⟩
    · dsimp only; rw [ite_eq_left (by omega : 0 ≤ d + 2), start]
    · dsimp only; rw [ite_eq_right (by omega : ¬ d + 1 + 2 ≤ d + 2)]
    · intro i hi
      dsimp only
      rw [ite_eq_left (by omega : i ≤ d + 2)]
      by_cases h : i < d + 2
      · rw [ite_eq_left (show i+1 ≤ d+2 from h)]; exact step i h
      · rw [ite_eq_right (by omega : ¬ i + 1 ≤ d + 2), show i = d + 2 by omega, finish]
        exact zb

def row (a b c t : Fin 3) : Fin 3 :=
  if t = 0 then a + c else if t = 1 then -(a + b) + c else b + c

/-- Each internal edge is the triangle edge opposite the missing vertex.
Its positive tail is the successor of that vertex. -/
def tail (a b c t : Fin 3) : Fin 3 :=
  if t = 0 then cycNext (by decide) (b + c)
  else if t = 1 then cycNext (by decide) (a + c) else b + c

theorem row_inj : ∀ a b c : Fin 3, a ≠ b → ∀ i j, row a b c i = row a b c j → i = j := by
  decide

theorem tail_inj : ∀ a b t c d : Fin 3, tail a b c t = tail a b d t → c = d := by
  decide

theorem internal : ∀ a b c t : Fin 3, a ≠ b → t ≠ 2 →
    SameUndirEdge (row a b c t) (row a b c (cycNext (by decide) t))
      (tail a b c t) (cycNext (by decide) (tail a b c t)) := by
  unfold SameUndirEdge
  decide

variable {m : ℕ} (hm : 2 ≤ m)

def slot (i : Fin (m * 3)) : Cell m 3 :=
  (⟨i.val / 3, by omega⟩, ⟨i.val % 3, by omega⟩)

theorem slot_injective : Function.Injective (slot (m := m)) := by
  intro i j he
  have h := congrArg (fun z : Cell m 3 => z.1.val) he
  have g := congrArg (fun z : Cell m 3 => z.2.val) he
  change i.val / 3 = j.val / 3 at h
  change i.val % 3 = j.val % 3 at g
  exact Fin.ext (by omega)

include hm in
theorem next_slot (i : Fin (m * 3)) :
    slot (cycNext (by omega) i) =
      (if (slot i).2 = 2 then (cycNext (by omega) (slot i).1, 0)
       else ((slot i).1, cycNext (by decide) (slot i).2)) := by
  have h : (slot i).2 = 2 ↔ i.val % 3 = 2 := Fin.ext_iff
  by_cases last : i.val + 1 < m * 3
  · have hl : i.val % 3 = 2 → i.val / 3 + 1 < m := by omega
    split
    · rename_i e
      have he := h.mp e
      apply Prod.ext <;> apply Fin.ext
      · change ((i.val + 1) % (m * 3)) / 3 = (i.val / 3 + 1) % m
        rw [Nat.mod_eq_of_lt last, Nat.mod_eq_of_lt (hl he)]
        omega
      · change ((i.val + 1) % (m * 3)) % 3 = 0
        rw [Nat.mod_eq_of_lt last]
        omega
    · rename_i e
      have he := mt h.mpr e
      apply Prod.ext <;> apply Fin.ext
      · change ((i.val + 1) % (m * 3)) / 3 = i.val / 3
        rw [Nat.mod_eq_of_lt last]; omega
      · change ((i.val + 1) % (m * 3)) % 3 = (i.val % 3 + 1) % 3
        rw [Nat.mod_eq_of_lt last]; omega
  · rw [ite_eq_left (h.mpr (by omega))]
    apply Prod.ext <;> apply Fin.ext
    · change ((i.val + 1) % (m * 3)) / 3 = (i.val / 3 + 1) % m
      rw [show i.val + 1 = m * 3 by omega, show i.val / 3 + 1 = m by omega,
        Nat.mod_self, Nat.mod_self]
    · change ((i.val + 1) % (m * 3)) % 3 = 0
      rw [show i.val + 1 = m * 3 by omega, Nat.mod_self]

def vertices (f : ℕ → Fin 3) (c : Fin 3) (z : Cell m 3) : Cell m 3 :=
  (z.1, row (f z.1.val) (f (z.1.val + 1)) c z.2)

def occurrence (f : ℕ → Fin 3) (c : Fin 3) (z : Cell m 3) : Fin 3 × Cell m 3 :=
  (z.2, z.1, tail (f z.1.val) (f (z.1.val + 1)) c z.2)

include hm in
theorem check (r : ℕ) (f : ℕ → Fin 3) (step : ∀ i < m, f i ≠ f (i + 1))
    (last : ∀ c : Fin 3, rotate (by decide) r (f m + c) = f 0 + c)
    (c : Fin 3) (i : Fin (m * 3)) :
    (graph hm (by decide : 3 ≤ 3) (rotate (by decide) r)).Uses
      (vertices f c (slot i)) (vertices f c (slot (cycNext (by omega) i)))
      (occurrence f c (slot i)) := by
  rw [next_slot hm]
  generalize slot i = z
  rcases z with ⟨j, t⟩
  by_cases ht : t = 2
  · subst t
    simp only [EdgeIdGraph.Uses, graph, occurrence, vertices, advance, tail, row, ↓reduceIte]
    refine .inl ⟨rfl, Prod.ext rfl ?_⟩
    change f ((j.val + 1) % m) + c = if j.val + 1 < m then f (j.val + 1) + c
      else rotate (by decide) r (f (j.val + 1) + c)
    by_cases h : j.val + 1 < m
    · rw [ite_eq_left h, Nat.mod_eq_of_lt h]
    · rw [ite_eq_right h, show j.val + 1 = m by omega, Nat.mod_self, last]
  · simp only [EdgeIdGraph.Uses, graph, occurrence, vertices, advance, ht, ↓reduceIte]
    exact SameUndirEdge.map (fun a => (j, a)) (internal _ _ c t (step _ j.isLt) ht)

end Triangle

open Triangle

theorem triangle {m : ℕ} (hm : 2 ≤ m) (r : ℕ) : Solved m 3 r hm (by decide) := by
  have phase : ∃ b : Fin 3, ∀ c : Fin 3, rotate (by decide) r (b + c) = 0 + c := by
    have small : ∀ a : Fin 3, ∃ b : Fin 3, ∀ c : Fin 3,
        rotate (by decide) a.val (b + c) = 0 + c := by decide
    obtain ⟨b, hb⟩ := small ⟨r % 3, by omega⟩
    refine ⟨b, fun c => ?_⟩
    apply Fin.ext
    have h := congrArg Fin.val (hb c)
    change ((b + c).val + r % 3) % 3 = (0 + c).val at h
    change ((b + c).val + r) % 3 = (0 + c).val
    omega
  obtain ⟨b, hb⟩ := phase
  obtain ⟨f, h₀, hm', step⟩ := phases m hm 0 b
  have last (c) : rotate (by decide) r (f m + c) = f 0 + c := by rw [hm', h₀, hb]
  have size : m * 3 = Fintype.card (Cell m 3) := by simp [Cell]
  refine labelled_of_tours size (by omega) (fun c i => vertices f c (slot i))
    (fun c i => occurrence f c (slot i)) ?_ ?_ (check hm r f step last)
  · intro c
    apply bijective_of_injection _
    refine ⟨?_, (Fintype.card_fin _).trans size⟩
    intro i j h
    apply slot_injective
    change vertices f c (slot i) = vertices f c (slot j) at h
    generalize slot i = x, slot j = y at h ⊢
    rcases x with ⟨a, u⟩
    rcases y with ⟨b, v⟩
    have ab : a = b := congrArg Prod.fst h
    subst b
    exact Prod.ext rfl (row_inj _ _ c (step _ a.isLt) u v (congrArg Prod.snd h))
  · apply bijective_of_injection _
    refine ⟨?_, by simp [Cell]⟩
    rintro ⟨c, i⟩ ⟨d, j⟩ (h : occurrence f c (slot i) = occurrence f d (slot j))
    have he : slot i = slot j :=
      congrArg (fun p : Fin 3 × Cell m 3 => (p.2.1, p.1)) h
    have hij := slot_injective he
    subst j
    have eq := congrArg (fun p : Fin 3 × Cell m 3 => p.2.2) h
    exact Prod.ext (tail_inj (f (slot i).1.val) (f ((slot i).1.val + 1)) (slot i).2 c d eq) rfl

end Alspach8Reg.Grid
