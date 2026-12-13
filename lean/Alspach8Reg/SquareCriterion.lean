module

public import Alspach8Reg.SquareLayer

@[expose] public section

namespace Alspach8Reg.Grid.Square

variable {r : ℕ} {p : Paint}

theorem previous_other (j : Fin 3) :
    back j ≠ j ∧ succH j ≠ j ∧ back j ≠ succH j :=
  (by decide : ∀ i : Fin 3, back i ≠ i ∧ succH i ≠ i ∧ back i ≠ succH i) j

theorem land_parts (hr : r < 4) (even : r % 2 = 0) (j : Fin 3) (t : Bool) (x y : Fin 4) :
    partition t (landing r j x) = partition t (landing r j y) ↔
      partition t x = partition t y := by
  rcases (show r = 0 ∨ r = 2 by omega) with rfl | rfl
  · revert y x t j
    decide
  · revert y x t j
    decide

/-- If the incoming and outgoing partitions agree, the other two colours
exhaust both horizontal copies of every edge crossing that partition. -/
theorem saturated (two : (ring r).TwoAt p) (j a b : Fin 3)
    (ain : ∀ x, out p (back j) x ≠ a) (bout : ∀ x, out p j x ≠ b)
    (t : Bool)
    (prev : ∀ x y, out p (back j) x = out p (back j) y →
      partition t (landing r (back j) x) = partition t (landing r (back j) y))
    (post : ∀ x y, out p j x = out p j y → partition t x = partition t y)
    (h : Fin 4) (cut : partition t h ≠ partition t (succH h)) :
    rail p j h a ∧ rail p j h b := by
  constructor
  · by_cases g : out p j h = a
    · have ne : out p j (succH h) ≠ a := fun e => cut (post _ _ (g.trans e.symm))
      have hx := (both_rails two (fun x _ => ain x) ne).2
      rwa [succ_back] at hx
    · exact (both_rails two (fun x _ => ain x) g).1
  · by_cases g : ∃ x, landing r (back j) x = h ∧ out p (back j) x = b
    · obtain ⟨x, hx, ex⟩ := g
      have ne (y) (hy : landing r (back j) y = succH h) : out p (back j) y ≠ b := by
        intro ey
        have e := prev x y (ex.trans ey.symm)
        rw [hx, hy] at e
        exact cut e
      have hx := (both_rails two ne (bout _)).2
      rwa [succ_back] at hx
    · exact (both_rails two (fun x e f => g ⟨x, e, f⟩) (bout h)).1

theorem third_rail {j c a b : Fin 3} {h : Fin 4} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) (full : rail p j h a ∧ rail p j h b) (used : rail p j h c) : False := by
  unfold rail at *
  grind

theorem alternate (hr : r < 4) (even : r % 2 = 0) (two : (ring r).TwoAt p)
    (one : (ring r).ConnectedColours p) (paired : ∀ j, Paired (out p j))
    (miss : Fin 3 → Fin 3) (inject : Function.Injective miss)
    (absent : ∀ j h, out p j h ≠ miss j)
    (present : ∀ i j, i ≠ j → ∃ h, out p i h = miss j)
    (j : Fin 3) : TypeOf (out p (back j)) ≠ TypeOf (out p j) := by
  intro same
  let t := TypeOf (out p j)
  let c := miss (succH j)
  obtain ⟨pj, sj, ps⟩ := previous_other j
  obtain ⟨u, hu⟩ := present (back j) (succH j) ps
  obtain ⟨v, hv⟩ := present j (succH j) sj.symm
  have prev (x y) (he : out p (back j) x = out p (back j) y) :
      partition t (landing r (back j) x) = partition t (landing r (back j) y) := by
    apply (land_parts hr even _ _ _ _).mpr
    have g := (paired (back j) x y).mp he
    rw [same] at g
    exact g
  have post (x y) (he : out p j x = out p j y) : partition t x = partition t y :=
    (paired j x y).mp he
  let region (z : Point) : Prop :=
    (if z.1 = j then partition t z.2
     else if z.1 = back j then partition t (landing r (back j) u)
     else partition t v) = true
  have lateralEq (h) (onRail : rail p j h c) : partition t h = partition t (succH h) := by
    by_contra cut
    have full := saturated two j _ _ (absent (back j)) (absent j) t prev post h cut
    exact third_rail (inject.ne pj) (inject.ne ps) (inject.ne sj.symm) full onRail
  have changeRow (i h) (e : out p i h = c) :
      region (i,h) ↔ region (succH i, landing r i h) := by
    have alternatives : i = back j ∨ i = j ∨ i = succH j := by omega
    rcases alternatives with g | g | g
    · subst i
      have eq := prev u h (hu.trans e.symm)
      have next : succH (back j) = j := next_back j
      simp [region, pj, next, eq]
    · subst i
      have eq := post h v (e.trans hv.symm)
      simp [region, sj, ps.symm, eq]
    · subst i; exact (absent _ _ e).elim
  have constant := one c region (by
    rintro ⟨a, i, h⟩ col
    by_cases vert : a = 2
    · subst a
      exact changeRow i h col
    · change region (i,h) ↔ region (advance (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (rotate (by decide) r) a (i,h))
      unfold advance
      rw [ite_eq_right vert]
      by_cases ij : i = j
      · subst i
        have railC : rail p j h c := by
          rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
          · exact .inl col
          · exact .inr col
        change region (j,h) ↔ region (j,succH h)
        simp [region, lateralEq h railC]
      · simp [region, ij]) (j,0) (j,2)
  have yes : partition t 0 = true := (by decide : ∀ a, partition a 0 = true) t
  have no : partition t 2 = false := (by decide : ∀ a, partition a 2 = false) t
  simp [region, yes, no] at constant

end Alspach8Reg.Grid.Square

namespace Alspach8Reg.Grid

open Square

theorem three_cut_obstruction {r : ℕ} (hr : r < 4) (even : r % 2 = 0) :
    ¬ Solved 3 4 r (by decide) (by decide) := by
  rintro ⟨hn, v, edges, bij, part, walk⟩
  let n := Fintype.card Point
  have size : n = 12 := by simp [n]
  have hn' : 0 < n := by omega
  let e : Fin 3 × Fin n ≃ Edge := Equiv.ofBijective _ part
  let p : Paint := fun g => (e.symm g).1
  have hw (c i) : (ring r).Uses (v c i) (v c (cycNext hn' i)) (e (c,i)) := walk c i
  have two : (ring r).TwoAt p := (ring r).two_at_of_tours (by omega : 3 ≤ n) v bij e hw
  have one : (ring r).ConnectedColours p := (ring r).connected_colours hn' v bij e hw
  have bad : 3 % 2 ≠ r % 2 := by omega
  have en : Even n := ⟨6, by omega⟩
  choose miss missAt using fun a => missed (by decide : 2 ≤ 3) bad a hn' en v e hw
  have absent (j h) : out p j h ≠ miss j := by
    intro g
    let i := (e.symm (2,j,h)).2
    have eq : e (miss j,i) = (2,j,h) := by
      rw [← g]
      exact e.apply_symm_apply _
    apply missAt j i
    rw [eq]; exact ⟨rfl, rfl⟩
  have twice (a b : Fin 3) (ne : a ≠ b) (g : ∀ h, out p a h ≠ miss b) : False := by
    have m₁ (i) : ¬ atCut a (e (miss b,i)) := by
      intro cut
      have eq : (2,a,(e (miss b,i)).2.2) = e (miss b,i) :=
        Prod.ext cut.1.symm (Prod.ext cut.2.symm rfl)
      apply g (e (miss b,i)).2.2
      unfold out p
      rw [eq, Equiv.symm_apply_apply]
    have m₂ := missAt b
    have cut := not_two_missed (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (rotate (by decide : 0 < 4) r)
      hn' (v (miss b)) (edges (miss b)) (bij (miss b)).2 (walk (miss b))
    exact (lt_or_gt_of_ne ne).elim (fun h => cut a b h m₁ m₂) (fun h => cut b a h m₂ m₁)
  have inject : Function.Injective miss := by
    intro a b he
    by_contra ne
    exact twice a b ne (by rw [← he]; exact absent a)
  have present (a b) (ne : a ≠ b) : ∃ h, out p a h = miss b := by
    by_contra! g
    exact twice a b ne g
  have paired (j) : Paired (out p j) := by
    obtain ⟨pj, sj, ps⟩ := previous_other j
    obtain ⟨u, hu⟩ := present j (back j) pj.symm
    obtain ⟨v', hv⟩ := present j (succH j) sj.symm
    refine classify _ ⟨u, v', fun h => ps (inject (hu.symm.trans (h.trans hv)))⟩
      (not_singleton_cut (by decide : 2 ≤ 3) bad j hn' en v e hw) ?_
    rcases no_isolated two (absent (back j)) u hu with left | right
    · exact ⟨back u, by rw [show succH (back u) = u from next_back u, left, hu]⟩
    · exact ⟨u, hu.trans right.symm⟩
  let t (i : Fin 3) := TypeOf (out p i)
  have unequal (j : Fin 3) : t (back j) ≠ t j :=
    alternate hr even two one paired miss inject absent present j
  have a : t 2 ≠ t 0 := unequal 0
  have b : t 0 ≠ t 1 := unequal 1
  have c : t 1 ≠ t 2 := unequal 2
  exact (by decide : ∀ x y z : Bool, z ≠ x → x ≠ y → y ≠ z → False) _ _ _ a b c

/-- Complete criterion for an ordinary doubled square with non-involutory
outer direction. The zero twist at period two is excluded. -/
theorem square_iff {m r : ℕ} (hm : 2 ≤ m) (hr : r < 4) (nz : m = 2 → r ≠ 0) :
    Solved m 4 r hm (by decide) ↔ (3 ≤ m → m % 2 = r % 2) := by
  refine ⟨?_, four hm hr nz⟩
  intro h long
  by_cases big : 4 ≤ m
  · exact (square_criterion big hr).mp h
  have eq : m = 3 := by omega
  subst m
  by_contra bad
  exact three_cut_obstruction hr (by omega) h

end Alspach8Reg.Grid
