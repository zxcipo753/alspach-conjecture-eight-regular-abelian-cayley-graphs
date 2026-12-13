module

public import Alspach8Reg.GridExtension

@[expose] public section

namespace Alspach8Reg.Grid

variable {m w : ℕ} {P : ℕ → Row w} {φ : Fin w → Fin w}
  {B : Port w} {U V : Row w}

theorem iterate_band (hm : 2 ≤ m) (weld : Weld m φ P) (close : Closed m φ P)
    (band : Band B U V) (seam : P (m - 1) 2 = B) (n : ℕ) :
    ∃ R : ℕ → Row w, Weld (m + 2 * n) φ R ∧ Closed (m + 2 * n) φ R ∧
      R (m + 2 * n - 1) 2 = B := by
  induction n with
  | zero => exact ⟨P, weld, close, seam⟩
  | succ n ih =>
    obtain ⟨R, hr, h, endRow⟩ := ih
    rw [Nat.mul_succ, ← Nat.add_assoc]
    refine ⟨extend (m + 2 * n) R U V, extend_weld (by omega) hr band endRow,
      extend_closed (by omega) h band endRow, ?_⟩
    funext x
    unfold extend
    rw [ite_eq_right (by omega : ¬ m + 2*n + 2 - 1 < m + 2*n),
      ite_eq_right (by omega : m + 2*n + 2 - 1 ≠ m + 2*n), band.exit]

theorem every_period (hm : 2 ≤ m) (hw : 3 ≤ w) (surj : Function.Surjective φ)
    (weld : Weld m φ P) (close : Closed m φ P)
    (band : Band B U V) (seam : P (m - 1) 2 = B) (n : ℕ) :
    HasEdgeIdKHamiltonDecomp (graph (by omega : 2 ≤ m + 2 * n) hw φ) 3 := by
  obtain ⟨R, hr, h, _⟩ := iterate_band hm weld close band seam n
  exact paint_works _ _ surj hr h

/-- Decimal digits 0,1,2 denote the three forward colours. Digits 3,4,5
denote their reversals. Each row stores both parallel edges and the exit. -/
def readInk (code i : ℕ) : Ink 3 :=
  let d := code / 10 ^ i % 10
  (⟨d % 3, by omega⟩, decide (3 ≤ d))

def decodeRow (w code : ℕ) (j : ℕ) : Row w :=
  fun a h => readInk code ((3 * j + a.val) * w + h.val)

def rowTest (m : ℕ) (φ : Fin w → Fin w) (P : ℕ → Row w) : Prop :=
  ∀ j : Fin m, ∀ h u,
    Fits (P ((j.val + 1) % m)) (turn (m := m) φ j.val h) (P j.val 2 h) u

def bandTest (B : Port w) (U V : Row w) : Prop :=
  (∀ c, ∃ h, (B h).1 = c) ∧
  (∀ h u, Fits U h (B h) u) ∧
  (∀ h u, Fits V h (U 2 h) u) ∧
  (∀ h, V 2 h = B h) ∧
  (∀ h, (U 2 h).1 = (B (succH h)).1) ∧
  ∀ h c, (B (succH h)).1 ≠ c →
    ((U 0 h).1 = c ∨ (U 1 h).1 = c) ∧ ((V 0 h).1 = c ∨ (V 1 h).1 = c)

theorem checked_band (hm : 2 ≤ m) (hw : 3 ≤ w) (r : ℕ) (t : Table) (base patch : ℕ)
    (test : t.test hm hw (rotate (by omega) r) = true)
    (matchRows : t.checkPaint hm hw (decodeRow w base) = true)
    (onto : ∀ x : Fin w, ∃ y, rotate (by omega) r y = x)
    (checkRows : rowTest m (rotate (by omega) r) (decodeRow w base))
    (checkPatch : bandTest (decodeRow w base (m - 1) 2)
      (decodeRow w patch 0) (decodeRow w patch 1)) (n : ℕ) :
    Solved (m + 2 * n) w r (by omega) hw := by
  obtain ⟨a,b,c,d,e,f⟩ := checkPatch
  have cert : Band (decodeRow w base (m - 1) 2)
      (decodeRow w patch 0) (decodeRow w patch 1) := ⟨a,b,c,d,e,f⟩
  exact every_period hm hw onto (P := decodeRow w base)
    (fun j hj => checkRows ⟨j,hj⟩) (from_table hm hw t test matchRows) cert rfl n

end Alspach8Reg.Grid

namespace Alspach8Reg.Grid

variable {w : ℕ}

def alternateInk (a : Fin 3) (i : Fin 3) := Equiv.swap a 2 i

theorem other_ink (a c : Fin 3) (h : a ≠ c) :
    alternateInk a 0 = c ∨ alternateInk a 1 = c :=
  (by decide : ∀ i j : Fin 3, i ≠ j → alternateInk i 0 = j ∨ alternateInk i 1 = j) a c h

theorem fits_of_signs (R : Row w) (h : Fin w) (b : Ink 3)
    (s : Fin 3 → Bool) (pos : ∀ c, Fits R h b (c,s c))
    (neg : ∀ c, Fits R h b (c,!(s c))) : ∀ u, Fits R h b u := by
  rintro ⟨c,i⟩
  rcases (by decide : ∀ a b : Bool, b = a ∨ b = !a) (s c) i with he | he
  · rw [he]; exact pos c
  · rw [he]; exact neg c

theorem band_exists (B : Port w) (mixed : ∀ c, ∃ h, (B h).1 = c) :
    ∃ U V, Band B U V := by
  choose s hs using fun c => Insertion.visits_exist (circle w) circle_cyclic
    (fun h => (B h).1 = c) (mixed c) (fun h => (B h).2)
  let a (h : Fin w) := (B (succH h)).1
  let t (h : Fin w) (i : Fin 3) := alternateInk (a h) i
  let U : Row w := fun i h => (t h i,s (t h i) h)
  let V : Row w := fun i h => if i = 2 then B h else (t h i,!(s (t h i) h))
  have top (h) : U 2 h = (a h,s (a h) h) := by
    simp [U,t,alternateInk]
  have bot (h) : V 2 h = B h := ite_eq_left rfl
  have next (h : Fin w) : succH (back h) = h := next_back _
  have prior (h) : a (back h) = (B h).1 := by unfold a; rw [next]
  have start (h c) (e : (B h).1 = c) : B h = (c,s c h) :=
    Prod.ext e ((hs c).1 h e).symm
  have step (h c) (e : (B h).1 ≠ c) : s c (back h) = s c h := by
    have he : circle w (back h) = h := next h
    have g := (hs c).2 (back h) (by rw [he]; exact e)
    rwa [he] at g
  have rails (h c) (g : a h ≠ c) :
      (U 0 h = (c,s c h) ∨ U 1 h = (c,s c h)) ∧
      (V 0 h = (c,!(s c h)) ∨ V 1 h = (c,!(s c h))) := by
    have h₀ : t h 0 = c ∨ t h 1 = c := other_ink _ _ g
    rcases h₀ with eq | eq
    · exact ⟨.inl (by unfold U; rw [eq]),.inl (by simp [V,eq])⟩
    · exact ⟨.inr (by unfold U; rw [eq]),.inr (by simp [V,eq])⟩
  refine ⟨U,V,mixed,?_,?_,bot,fun h => by rw [top h],?_⟩
  · intro h
    apply fits_of_signs U h (B h) (fun c => s c h)
    · intro c
      by_cases g : a h = c
      · exact .inr (.inr (.inl (by rw [top,g])))
      · exact (rails h c g).1.elim Or.inl (fun e => .inr (.inl e))
    · intro c
      right; right; right
      by_cases g : (B h).1 = c
      · exact .inr (.inr (by simp only [start h c g,reverseInk]))
      obtain e | e := (rails (back h) c (by rwa [prior])).1
      · exact .inl (by simp only [e,step h c g,reverseInk])
      · exact .inr (.inl (by simp only [e,step h c g,reverseInk]))
  · intro h
    apply fits_of_signs V h (U 2 h) (fun c => s c h)
    · intro c
      right; right
      by_cases g : (B h).1 = c
      · exact .inl ((bot h).trans (start h c g))
      obtain e | e := (rails (back h) c (by rwa [prior])).2
      · exact .inr (.inl (by rw [e,step h c g]; simp [reverseInk]))
      · exact .inr (.inr (.inl (by rw [e,step h c g]; simp [reverseInk])))
    · intro c
      by_cases g : a h = c
      · right; right; right; right; right
        rewrite [top,g]
        rfl
      exact (rails h c g).2.elim Or.inl (fun e => .inr (.inl e))
  · intro h c g
    obtain ⟨u,v⟩ := rails h c g
    exact ⟨u.imp (congrArg Prod.fst) (congrArg Prod.fst),
      v.imp (congrArg Prod.fst) (congrArg Prod.fst)⟩

end Alspach8Reg.Grid
