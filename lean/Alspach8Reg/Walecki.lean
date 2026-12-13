module

public import Alspach8Reg.Transport

@[expose] public section

namespace Alspach8Reg.Walecki

abbrev Prism := Bool × Fin 8

def Adj (x y : Prism) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2)

/-- Offsets 0,-1,1,-2,2,-3,3,-4. -/
def path (c : Fin 4) (j : Fin 8) : Fin 8 :=
  ⟨(c.val + (if j.val % 2 = 0 then j.val / 2 else 7 - j.val / 2)) % 8,
    Nat.mod_lt _ (by decide)⟩

def colour (x y : Prism) := ((x.2.val + y.2.val + 1) % 8) / 2

def tour (c : Fin 4) (i : Fin 16) : Prism :=
  if h : i.val < 8 then (false, path c ⟨i.val, h⟩)
  else (true, path c ⟨15 - i.val, by omega⟩)

def pos (b : Bool) (i : Fin 8) : Fin 16 :=
  if b then ⟨15 - i.val, by omega⟩ else ⟨i.val, by omega⟩

theorem at_pos (c : Fin 4) (b : Bool) (i : Fin 8) : tour c (pos b i) = (b, path c i) := by
  cases b
  · simp [pos, tour, i.isLt]
  · have h : ¬ 15 - i.val < 8 := by omega
    have eq : (⟨15 - (15 - i.val), by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
    simp only [pos, ↓reduceIte, tour, h, ↓reduceDIte]
    rw [eq]

theorem pos_onto : Function.Surjective (fun z : Prism => pos z.1 z.2) := by
  intro i
  by_cases h : i.val < 8
  · exact ⟨(false, ⟨i.val, h⟩), rfl⟩
  · refine ⟨(true, ⟨15 - i.val, by omega⟩), Fin.ext ?_⟩
    change 15 - (15 - i.val) = i.val
    omega

theorem tour_bij (c : Fin 4) : Function.Bijective (tour c) := by
  have h : ∀ a : Fin 4, ∀ x : Fin 8, ∃ i : Fin 8, path a i = x := by decide
  apply bijective_of_surjection _
  refine ⟨?_, by simp [Prism]⟩
  rintro ⟨b, x⟩
  obtain ⟨i, rfl⟩ := h c x
  exact ⟨pos b i, at_pos c b i⟩

theorem along (i : Fin 8) (h : i.val < 7) :
    cycNext (by decide) (pos false i) = pos false (cycNext (by decide) i) ∧
    cycNext (by decide) (pos true (cycNext (by decide) i)) = pos true i := by
  constructor <;> apply Fin.ext <;> simp [pos, cycNext] <;> omega

def Valid (c : Fin 4) (x y : Prism) : Prop := Adj x y ∧ colour x y = c.val

theorem rail (c : Fin 4) (b : Bool) (i : Fin 8) (h : i.val < 7) :
    Valid c (b, path c i) (b, path c (cycNext (by decide) i)) := by
  have check : ∀ a : Fin 4, ∀ j : Fin 8, j.val < 7 →
      path a j ≠ path a (cycNext (by decide) j) ∧
      ((path a j).val + (path a (cycNext (by decide) j)).val + 1) % 8 / 2 = a.val := by
    decide
  exact ⟨.inl ⟨rfl, (check c i h).1⟩, (check c i h).2⟩

theorem travel (c : Fin 4) (i : Fin 16) :
    Valid c (tour c i) (tour c (cycNext (by decide) i)) := by
  obtain ⟨⟨b, j⟩, hj⟩ := pos_onto i
  change pos b j = i at hj
  subst i
  cases b with
  | false =>
    by_cases h : j.val < 7
    · rw [(along j h).1, at_pos, at_pos]
      exact rail c false j h
    · have he : j = 7 := Fin.ext (by change j.val = 7; omega)
      rw [he, show cycNext (by decide) (pos false 7) = pos true 7 from rfl, at_pos, at_pos]
      refine ⟨.inr ⟨by simp, rfl⟩, ?_⟩
      exact (by decide : ∀ a : Fin 4, colour (false, path a 7) (true, path a 7) = a.val) c
  | true =>
    by_cases h : j.val = 0
    · have he : j = 0 := Fin.ext h
      rw [he, show cycNext (by decide) (pos true 0) = pos false 0 from rfl, at_pos, at_pos]
      refine ⟨.inr ⟨by simp, rfl⟩, ?_⟩
      exact (by decide : ∀ a : Fin 4, colour (true, path a 0) (false, path a 0) = a.val) c
    · let l : Fin 8 := ⟨j.val - 1, by omega⟩
      have hl : l.val < 7 := by dsimp [l]; omega
      have eq : cycNext (by decide) l = j := by
        apply Fin.ext
        change (j.val - 1 + 1) % 8 = j.val
        omega
      rw [← eq, (along l hl).2, at_pos, at_pos]
      obtain ⟨hadj, col⟩ := rail c true l hl
      refine ⟨?_, ?_⟩
      · exact .inl ⟨rfl, fun e => (hadj.elim (fun z => z.2 e.symm) (fun z => z.1 rfl))⟩
      · unfold colour at col ⊢
        rw [Nat.add_comm _ (path c l).val]
        exact col

theorem covers (x y : Prism) (hxy : Adj x y) :
    ∃ c i, SameUndirEdge x y (tour c i) (tour c (cycNext (by decide) i)) := by
  rcases x with ⟨a, x⟩
  rcases y with ⟨b, y⟩
  change (a = b ∧ x ≠ y) ∨ (a ≠ b ∧ x = y) at hxy
  rcases hxy with ⟨rfl, h⟩ | ⟨h, rfl⟩
  · have check : ∀ u v : Fin 8, u ≠ v → ∃ c : Fin 4, ∃ j : Fin 8, j.val < 7 ∧
        ((u = path c j ∧ v = path c (cycNext (by decide) j)) ∨
         (v = path c j ∧ u = path c (cycNext (by decide) j))) := by
      decide
    obtain ⟨c, j, hj, hpair⟩ := check x y h
    cases a
    · refine ⟨c, pos false j, ?_⟩
      rw [(along j hj).1, at_pos, at_pos]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
    · refine ⟨c, pos true (cycNext (by decide) j), ?_⟩
      rw [(along j hj).2, at_pos, at_pos]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
  · have ends : ∀ z : Fin 8, ∃ c : Fin 4, z = path c 0 ∨ z = path c 7 := by decide
    obtain ⟨c, he | he⟩ := ends x
    · refine ⟨c, pos true 0, ?_⟩
      rw [show cycNext (by decide) (pos true 0) = pos false 0 from rfl, at_pos, at_pos, he]
      cases a <;> cases b <;> simp_all [SameUndirEdge]
    · refine ⟨c, pos false 7, ?_⟩
      rw [show cycNext (by decide) (pos false 7) = pos true 7 from rfl, at_pos, at_pos, he]
      cases a <;> cases b <;> simp_all [SameUndirEdge]

theorem prism_tours : HasSimpleKHamiltonDecomp Adj 4 := by
  refine simple_of_tours (by simp [Prism] : 16 = Fintype.card Prism) (by decide)
    tour tour_bij (fun c i => (travel c i).1) ?_ covers
  intro c d hcd i j he
  apply hcd
  apply Fin.ext
  rw [← (travel c i).2, ← (travel d j).2]
  rcases he with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b]
  · rw [a, b]
    unfold colour
    rw [Nat.add_comm (tour d (cycNext (by decide) j)).2.val]

end Alspach8Reg.Walecki
