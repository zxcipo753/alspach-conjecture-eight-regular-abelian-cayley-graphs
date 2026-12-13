module

public import Alspach8Reg.Paint
public import Alspach8Reg.GridTables

@[expose] public section

namespace Alspach8Reg.Grid

variable {w m : ℕ} {φ : Fin w → Fin w} {P : ℕ → Row w}

def Horizontal (R : Row w) (c : Fin 3) (x : Fin w → Bool) : Prop :=
  ∀ a : Fin 3, a ≠ 2 → ∀ h, (R a h).1 = c → x h = x (cycNext (Nat.lt_of_le_of_lt (Nat.zero_le _) h.isLt) h)

def Runs (m : ℕ) (φ : Fin w → Fin w) (P : ℕ → Row w) (c : Fin 3)
    (f : ℕ → Fin w → Bool) : Prop :=
  ∀ j < m, Horizontal (P j) c (f j) ∧
    ∀ h, (P j 2 h).1 = c → f j h = f ((j + 1) % m) (turn (m := m) φ j h)

def Closed (m : ℕ) (φ : Fin w → Fin w) (P : ℕ → Row w) : Prop :=
  ∀ c f, Runs m φ P c f → ∃ v, ∀ j < m, ∀ h, f j h = v

theorem trace_iff (hm : 2 ≤ m) (hw : 3 ≤ w) :
    Closed m φ P ↔ MonochromeConnected (graph hm hw φ) (paint P) := by
  have transfer (c) (f : ℕ → Fin w → Bool) :
      Runs m φ P c f ↔
        ∀ e, (paint (m := m) P e).1 = c →
          f e.2.1.val e.2.2 = f (advance hm hw φ e.1 e.2).1.val (advance hm hw φ e.1 e.2).2 := by
    constructor
    · rintro r ⟨a, j, h⟩ he
      by_cases ha : a = 2
      · subst a; exact (r _ j.isLt).2 h he
      · change f j.val h = f (advance hm hw φ a (j, h)).1.val (advance hm hw φ a (j, h)).2
        unfold advance
        rw [ite_eq_right ha]
        exact (r _ j.isLt).1 a ha h he
    · intro g j hj
      constructor
      · intro a ha h he
        have e := g (a, ⟨j, hj⟩, h) he
        simp only [advance, ha, ↓reduceIte] at e
        exact e
      · exact fun h he => g (2, ⟨j, hj⟩, h) he
  constructor
  · intro closed c g law x y
    let f (j : ℕ) (h : Fin w) := g (⟨j % m, Nat.mod_lt _ (by omega)⟩, h)
    have eq (z : Cell m w) : f z.1.val z.2 = g z := by
      have e : (⟨z.1.val % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = z.1 :=
        Fin.ext (Nat.mod_eq_of_lt z.1.isLt)
      unfold f
      rw [e]
    have r : Runs m φ P c f := by
      apply (transfer c f).mpr
      intro e he
      rw [eq, eq]
      exact law e he
    obtain ⟨v, hv⟩ := closed c f r
    exact (eq x).symm.trans ((hv _ x.1.isLt _).trans ((hv _ y.1.isLt _).symm.trans (eq y)))
  · intro connected c f r
    let g (z : Cell m w) := f z.1.val z.2
    have h := connected c g ((transfer c f).mp r)
    let base : Cell m w := (⟨0, by omega⟩, ⟨0, by omega⟩)
    exact ⟨g base, fun j hj i => h (⟨j, hj⟩, i) base⟩

theorem paint_works (hm : 2 ≤ m) (hw : 3 ≤ w) (onto : Function.Surjective φ)
    (weld : Weld m φ P) (close : Closed m φ P) :
    HasEdgeIdKHamiltonDecomp (graph hm hw φ) 3 := by
  refine paint_tours _ (paint P) ?_ rfl (weld_hits hm hw onto weld) ((trace_iff hm hw).mp close)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact le_trans (by decide : 2 ≤ 2 * 3) (Nat.mul_le_mul hm hw)

def Table.checkPaint (hm : 2 ≤ m) (hw : 3 ≤ w) (t : Table) (P : ℕ → Row w) : Bool :=
  every (fun c => every (fun i => (paint P (t.edge hm hw c i)).1.val == c) (m * w)) 3

theorem from_table (hm : 2 ≤ m) (hw : 3 ≤ w) (t : Table)
    (check : t.test hm hw φ = true) (agree : t.checkPaint hm hw P = true) :
    Closed m φ P := by
  apply (trace_iff hm hw).mpr
  intro c f respect
  let v (i : Fin (m * w)) := t.vertex hm hw c.val i.val
  have row (i : Fin (m * w)) :
      digit t.positions (c.val * (m * w) + pack (v i)) = i.val ∧
        f (v i) = f (v (cycNext (by have := Nat.mul_le_mul hm hw; omega) i)) := by
    unfold Table.test at check
    have h := every_at (every_at check c) i
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    unfold Table.checkPaint at agree
    have g := every_at (every_at agree c) i
    have he := respect (t.edge hm hw c.val i.val) (Fin.ext (beq_iff_eq.mp g))
    refine ⟨h.1.1, ?_⟩
    have uses : (graph hm hw φ).Uses (v i) (v (cycNext (by
        have := Nat.mul_le_mul hm hw; omega) i)) (t.edge hm hw c.val i.val) := h.2
    rcases uses with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha, hb]; exact he
    · rw [ha, hb]; exact he.symm
  have onto : Function.Surjective v := by
    have inj : Function.Injective v := by
      intro i j h
      have he := (row i).1
      rw [h, (row j).1] at he
      exact Fin.ext he.symm
    exact (bijective_of_injection v ⟨inj, by simp [Cell]⟩).2
  have hn : 0 < m * w := Nat.mul_pos (by omega) (by omega)
  have all (a : ℕ) (ha : a < m * w) : f (v ⟨a, ha⟩) = f (v ⟨0, hn⟩) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      let i : Fin (m * w) := ⟨a, by omega⟩
      have eq : cycNext hn i = ⟨a+1, ha⟩ := Fin.ext (Nat.mod_eq_of_lt ha)
      rw [← eq, ← (row i).2]
      exact ih i.isLt
  intro x y
  obtain ⟨i, rfl⟩ := onto x
  obtain ⟨j, rfl⟩ := onto y
  exact (all _ i.isLt).trans (all _ j.isLt).symm

end Alspach8Reg.Grid
