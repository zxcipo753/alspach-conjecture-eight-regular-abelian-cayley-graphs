module

public import Alspach8Reg.TourIncidence

@[expose] public section

namespace Alspach8Reg.Grid.Square

abbrev Point := Cell 3 4
abbrev Edge := Fin 3 × Point
abbrev Paint := Edge → Fin 3

def ring (r : ℕ) := graph (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (rotate (by decide) r)

def out (p : Paint) (j : Fin 3) (h : Fin 4) := p (2,j,h)

def rail (p : Paint) (j : Fin 3) (h : Fin 4) (c : Fin 3) : Prop :=
  p (0,j,h) = c ∨ p (1,j,h) = c

def landing (r : ℕ) (j : Fin 3) (h : Fin 4) : Fin 4 :=
  turn (m := 3) (rotate (by decide) r) j.val h

theorem succ_back {w : ℕ} (x : Fin w) : back (succH x) = x :=
  (circle w).symm_apply_apply x

theorem lateral {r : ℕ} {p : Paint} {j c : Fin 3} {h : Fin 4}
    (noIn : ∀ x, landing r (back j) x = h → out p (back j) x ≠ c)
    (noOut : out p j h ≠ c) {e : Edge} (col : p e = c) (inc : (ring r).incident e (j,h)) :
    e.1 ≠ 2 ∧ e.2.1 = j ∧ (e.2.2 = h ∨ e.2.2 = back h) := by
  rcases e with ⟨a,i,z⟩
  have ne : a ≠ 2 := by
    rintro rfl
    change (i,z) = (j,h) ∨ (succH i, landing r i z) = (j,h) at inc
    rcases inc with f | f
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
      exact noOut col
    · have eq : i = back j := (succ_back i).symm.trans (congrArg back (Prod.mk.inj f).1)
      subst i
      exact noIn z (Prod.mk.inj f).2 col
  change (i,z) = (j,h) ∨ advance (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (rotate (by decide) r) a (i,z) = (j,h) at inc
  unfold advance at inc
  rw [ite_eq_right ne] at inc
  rcases inc with f | f
  · exact ⟨ne, (Prod.mk.inj f).1, .inl (Prod.mk.inj f).2⟩
  · exact ⟨ne, (Prod.mk.inj f).1,
      .inr ((succ_back z).symm.trans (congrArg back (Prod.mk.inj f).2))⟩

theorem both_rails {r : ℕ} {p : Paint} (two : (ring r).TwoAt p) {j c : Fin 3} {h : Fin 4}
    (noIn : ∀ x, landing r (back j) x = h → out p (back j) x ≠ c)
    (noOut : out p j h ≠ c) : rail p j h c ∧ rail p j (back h) c := by
  obtain ⟨⟨a,i,x⟩, ⟨b,l,y⟩, ca, cb, ha, hb, diff, _⟩ := two (j,h) c
  obtain ⟨na, ij, ox⟩ := lateral noIn noOut ca ha
  obtain ⟨nb, lj, oy⟩ := lateral noIn noOut cb hb
  change i = j at ij
  change l = j at lj
  subst i
  subst l
  change a ≠ 2 at na
  change b ≠ 2 at nb
  have ne : x ≠ y := by
    intro hxy
    subst y
    apply diff
    change SameUndirEdge (j,x)
      (advance (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (rotate (by decide) r) a (j,x)) (j,x)
      (advance (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (rotate (by decide) r) b (j,x))
    unfold advance
    rw [ite_eq_right na, ite_eq_right nb]
    exact .refl _ _
  have ra : rail p j x c := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · exact .inl ca
    · exact .inr ca
  have rb : rail p j y c := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
    · exact .inl cb
    · exact .inr cb
  change x = h ∨ x = back h at ox
  change y = h ∨ y = back h at oy
  grind

theorem no_isolated {r : ℕ} {p : Paint} (two : (ring r).TwoAt p) {j c : Fin 3}
    (miss : ∀ x, out p (back j) x ≠ c) (h : Fin 4) (hh : out p j h = c) :
    out p j (back h) = c ∨ out p j (succH h) = c := by
  by_contra! bad
  have left := (both_rails two (fun x _ => miss x) bad.1).1
  have right := (both_rails two (fun x _ => miss x) bad.2).2
  rw [succ_back] at right
  have get (x) (g : rail p j x c) : ∃ a : Fin 3, a ≠ 2 ∧ p (a,j,x) = c :=
    g.elim (fun t => ⟨0, by decide, t⟩) (fun t => ⟨1, by decide, t⟩)
  obtain ⟨a, na, ca⟩ := get (back h) left
  obtain ⟨b, nb, cb⟩ := get h right
  have inc : (ring r).incident (a,j,back h) (j,h) := by
    right
    change advance (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (rotate (by decide) r) a (j,back h) = _
    unfold advance
    rw [ite_eq_right na]
    exact Prod.ext rfl (next_back h)
  have diff : back h ≠ h := (by decide : ∀ x : Fin 4, back x ≠ x) h
  exact two.no_three (u := (a,j,back h)) (v := (b,j,h)) (w := (2,j,h))
    (fun e => diff (congrArg (fun z : Edge => z.2.2) e))
    (fun e => na (congrArg Prod.fst e)) (fun e => nb (congrArg Prod.fst e))
    ca cb hh inc (.inl rfl) (.inl rfl)

def TypeOf (f : Fin 4 → Fin 3) : Bool := decide (f 0 = f 1)

def partition (t : Bool) (h : Fin 4) : Bool :=
  if t then decide (h = 0 ∨ h = 1) else decide (h = 0 ∨ h = 3)

def Paired (f : Fin 4 → Fin 3) :=
  ∀ x y, (f x = f y ↔ partition (TypeOf f) x = partition (TypeOf f) y)

theorem classify (f : Fin 4 → Fin 3) (notConst : ∃ a b, f a ≠ f b)
    (noSingle : ∀ h, ¬ ∀ z, f z = f h → z = h)
    (adj : ∃ h, f h = f (succH h)) : Paired f := by
  have aux : ∀ a b c d : Fin 3, let g : Fin 4 → Fin 3 := ![a,b,c,d]
      (∃ i j, g i ≠ g j) → (∀ i, ¬ ∀ j, g j = g i → j = i) →
      (∃ i, g i = g (succH i)) → Paired g := by
    unfold Paired
    decide
  have eq : f = ![f 0,f 1,f 2,f 3] := by funext i; fin_cases i <;> rfl
  rw [eq] at notConst noSingle adj ⊢
  exact aux _ _ _ _ notConst noSingle adj

end Alspach8Reg.Grid.Square
