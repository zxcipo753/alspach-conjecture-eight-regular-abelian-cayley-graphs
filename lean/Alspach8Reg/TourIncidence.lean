module

public import Alspach8Reg.SquareParity

@[expose] public section

namespace Alspach8Reg.Grid

variable {m n : ℕ}

theorem tour_constant {X : Type} (hn : 0 < n) (v : Fin n → X)
    (onto : Function.Surjective v) (p : X → Prop)
    (step : ∀ i, p (v i) ↔ p (v (cycNext hn i))) (x y : X) : p x ↔ p y := by
  have all (a : ℕ) (ha : a < n) : p (v ⟨0,hn⟩) ↔ p (v ⟨a,ha⟩) := by
    induction a with
    | zero => rfl
    | succ a ih =>
      let i : Fin n := ⟨a, by omega⟩
      have eq : cycNext hn i = ⟨a+1,ha⟩ := Fin.ext (Nat.mod_eq_of_lt ha)
      rw [← eq, ← step]
      exact ih i.isLt
  obtain ⟨i, rfl⟩ := onto x
  obtain ⟨j, rfl⟩ := onto y
  exact (all _ i.isLt).symm.trans (all _ j.isLt)

/-- No spanning tour can miss the two cuts bounding a proper interval of rows. -/
theorem not_two_missed {w : ℕ} (hm : 2 ≤ m) (hw : 3 ≤ w) (φ : Fin w → Fin w) (hn : 0 < n)
    (v : Fin n → Cell m w) (e : Fin n → Fin 3 × Cell m w)
    (onto : Function.Surjective v)
    (walk : ∀ i, (graph hm hw φ).Uses (v i) (v (cycNext hn i)) (e i))
    (a b : Fin m) (lt : a < b) (ma : ∀ i, ¬ atCut a (e i)) (mb : ∀ i, ¬ atCut b (e i)) :
    False := by
  let inside (z : Cell m w) := a < z.1 ∧ z.1 ≤ b
  have keep (z : Fin 3 × Cell m w) (ha : ¬ atCut a z) (hb : ¬ atCut b z) :
      inside z.2 ↔ inside (advance hm hw φ z.1 z.2) := by
    rcases z with ⟨c, j, h⟩
    by_cases hc : c = 2
    · subst c
      have ja : j ≠ a := fun f => ha ⟨rfl, f⟩
      have jb : j ≠ b := fun f => hb ⟨rfl, f⟩
      change a < j ∧ j ≤ b ↔ a < cycNext (by omega) j ∧ cycNext (by omega) j ≤ b
      by_cases h : j.val + 1 < m
      · have val : (cycNext (by omega) j).val = j.val + 1 := Nat.mod_eq_of_lt h
        omega
      · have val : (cycNext (by omega) j).val = 0 := by
          change (j.val + 1) % m = 0
          rw [show j.val + 1 = m by omega, Nat.mod_self]
        omega
    · simp [advance, hc, inside]
  have constant := tour_constant hn v onto inside (by
    intro i
    have h := keep (e i) (ma i) (mb i)
    rcases walk i with ⟨g, f⟩ | ⟨g, f⟩
    · rw [g, f]; exact h
    · rw [g, f]; exact h.symm) (a, ⟨0,by omega⟩) (b, ⟨0,by omega⟩)
  exact (lt_irrefl a) (constant.mpr ⟨lt, le_rfl⟩).1

theorem square_obstruction (m r : ℕ) (hm : 4 ≤ m) (bad : m % 2 ≠ r % 2) :
    ¬ Solved m 4 r (by omega) (by decide) := by
  rintro ⟨hn, v, edges, bij, part, walk⟩
  let e := Equiv.ofBijective _ part
  have even : Even (Fintype.card (Cell m 4)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact ⟨2*m, by omega⟩
  choose miss hm' using fun a => missed (show 2 ≤ m by omega) bad a (by omega)
    even v e walk
  obtain ⟨a, b, ne, same⟩ := four_cuts hm miss
  have ha : ∀ i, ¬ atCut a (e (miss b, i)) := by rw [← same]; exact hm' a
  have hb := hm' b
  have h := not_two_missed (m := m) (by omega) (by decide : 3 ≤ 4) (rotate (by decide : 0 < 4) r)
    (by omega : 0 < Fintype.card (Cell m 4)) (v (miss b)) (edges (miss b))
    (bij (miss b)).2 (walk (miss b))
  exact (lt_or_gt_of_ne ne).elim (fun l => h a b l ha hb) (fun l => h b a l hb ha)

theorem square_criterion {m r : ℕ} (hm : 4 ≤ m) (hr : r < 4) :
    Solved m 4 r (by omega) (by decide) ↔ m % 2 = r % 2 := by
  constructor
  · exact fun h => Classical.byContradiction fun g => square_obstruction m r hm g h
  · exact fun h => four (by omega) hr (by omega) (fun _ => h)

end Alspach8Reg.Grid

namespace Alspach8Reg

namespace EdgeIdGraph

variable {V E : Type} (G : EdgeIdGraph V E)

def incident (e : E) (x : V) : Prop := (G.ends e).1 = x ∨ (G.ends e).2 = x

/-- The two incidences are distinct even as unordered pairs on at least
three vertices. They exhaust the colour at their shared vertex. -/
def TwoAt {k : ℕ} (col : E → Fin k) : Prop :=
  ∀ x c, ∃ e f, col e = c ∧ col f = c ∧ G.incident e x ∧ G.incident f x ∧
    ¬ G.Uses (G.ends e).1 (G.ends e).2 f ∧
    ∀ g, col g = c → G.incident g x → g = e ∨ g = f

theorem TwoAt.no_three {k : ℕ} {G : EdgeIdGraph V E} {col : E → Fin k}
    (h : G.TwoAt col) {x : V} {c : Fin k} {u v w : E} (uv : u ≠ v) (uw : u ≠ w)
    (vw : v ≠ w) (cu : col u = c) (cv : col v = c) (cw : col w = c)
    (iu : G.incident u x) (iv : G.incident v x) (iw : G.incident w x) : False := by
  obtain ⟨a,b,_,_,_,_,_,all⟩ := h x c
  have hu := all _ cu iu
  have hv := all _ cv iv
  have hw := all _ cw iw
  grind

theorem incidents {x y : V} {e : E} (h : G.Uses x y e) :
    G.incident e x ∧ G.incident e y := by
  rcases h with ⟨u,v⟩ | ⟨u,v⟩
  · exact ⟨.inl u.symm, .inr v.symm⟩
  · exact ⟨.inr u.symm, .inl v.symm⟩

theorem two_at_of_tours {n k : ℕ} (hn : 3 ≤ n) (v : Fin k → Fin n → V)
    (bij : ∀ c, Function.Bijective (v c)) (e : Fin k × Fin n ≃ E)
    (walk : ∀ c i, G.Uses (v c i) (v c (cycNext (by omega) i)) (e (c,i))) :
    G.TwoAt (fun g => (e.symm g).1) := by
  intro x c
  obtain ⟨i, rfl⟩ := (bij c).2 x
  let j := Grid.back i
  have prev : cycNext (by omega) j = i := Grid.next_back i
  refine ⟨e (c,i), e (c,j), ?_, ?_, (G.incidents (walk c i)).1, ?_, ?_, ?_⟩
  · dsimp only; rw [Equiv.symm_apply_apply]
  · dsimp only; rw [Equiv.symm_apply_apply]
  · have h := (G.incidents (walk c j)).2
    rwa [prev] at h
  · intro h
    have eq := step_unique hn (bij c).1 (SameUndirEdge.trans (walk c i)
      (SameUndirEdge.trans h (SameUndirEdge.symm (walk c j))))
    exact cycNext_ne (by omega) j (eq.symm.trans prev.symm)
  · intro g
    obtain ⟨⟨d,a⟩, rfl⟩ := e.surjective g
    dsimp only
    rw [Equiv.symm_apply_apply]
    change d = c → _
    intro eq ha
    subst c
    have h := walk d a
    have alt : v d a = v d i ∨ v d (cycNext (by omega) a) = v d i := by
      unfold Uses SameUndirEdge at h
      unfold incident at ha
      grind
    rcases alt with l | l
    · rw [(bij d).1 l]
      exact .inl rfl
    · have eq : a = j := (Grid.circle n).injective (((bij d).1 l).trans prev.symm)
      rw [eq]
      exact .inr rfl

def ConnectedColours {k : ℕ} (col : E → Fin k) : Prop :=
  ∀ c (p : V → Prop), (∀ g, col g = c → (p (G.ends g).1 ↔ p (G.ends g).2)) →
    ∀ x y, p x ↔ p y

theorem connected_colours {n k : ℕ} (hn : 0 < n) (v : Fin k → Fin n → V)
    (bij : ∀ c, Function.Bijective (v c)) (e : Fin k × Fin n ≃ E)
    (walk : ∀ c i, G.Uses (v c i) (v c (cycNext hn i)) (e (c,i))) :
    G.ConnectedColours (fun g => (e.symm g).1) := by
  intro c p h
  apply Grid.tour_constant hn (v c) (bij c).2 p
  intro i
  have he := h (e (c,i)) (by dsimp only; rw [Equiv.symm_apply_apply])
  rcases walk c i with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]; exact he
  · rw [a,b]; exact he.symm

end EdgeIdGraph

end Alspach8Reg
