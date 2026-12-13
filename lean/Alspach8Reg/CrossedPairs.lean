module

public import Alspach8Reg.ChordTrades

@[expose] public section

namespace Alspach8Reg.Grid.Crossed

variable {w : ℕ}

def flip : Equiv.Perm (Fin 2) := Equiv.swap 0 1

def pick (n : ℕ) : Fin 3 := if n = 0 then 0 else if n = 1 then 1 else 2

def lane (c : Fin 3) (n : ℕ) : Equiv.Perm (Fin 2) :=
  if pick n = c then flip else Equiv.refl _

def phase (c : Fin 3) (n : ℕ) : Equiv.Perm (Fin 2) :=
  if (c = 0 ∧ 0 < n) ∨ (c = 1 ∧ 1 < n) ∨ (c = 2 ∧ 1 < n ∧ n % 2 = 1)
  then flip else Equiv.refl _

theorem phase_succ (c : Fin 3) (n : ℕ) (i : Fin 2) :
    lane c n (phase c n i) = phase c (n+1) i := by
  have twice (j : Fin 2) : flip (flip j) = j := by fin_cases j <;> rfl
  by_cases h : n < 2
  · interval_cases n <;> fin_cases c <;> fin_cases i <;> rfl
  have choose : pick n = 2 := by unfold pick; split_ifs <;> first | rfl | omega
  unfold lane phase
  rw [choose]
  split_ifs <;> first | rfl | exact twice i | omega

theorem cyclic (hw : 6 ≤ w) (odd : w % 2 = 1) (c : Fin 3) (f : Fin 2 → Fin w → Bool)
    (step : ∀ i h, f i h = f (lane c h.val i) (succH h)) :
    ∀ i j h z, f i h = f j z := by
  let pos (n : ℕ) : Fin w := ⟨n%w,Nat.mod_lt _ (by omega)⟩
  have at_zero : pos w = pos 0 := Fin.ext (by
    change w%w = 0%w
    rw [Nat.mod_self,Nat.zero_mod])
  have walk (i) (n : ℕ) (hn : n ≤ w) : f i (pos 0) = f (phase c n i) (pos n) := by
    induction n with
    | zero =>
      have zero : phase c 0 = Equiv.refl _ := by simp [phase]
      rewrite [zero]
      rfl
    | succ n ih =>
      have h := step (phase c n i) (pos n)
      have next : succH (pos n) = pos (n+1) := by
        apply Fin.ext
        change (n%w + 1)%w = (n+1)%w
        rw [Nat.mod_add_mod]
      rw [show (pos n).val = n from Nat.mod_eq_of_lt hn,next,phase_succ] at h
      exact (ih (by omega)).trans h
  have wrap := walk 0 w le_rfl
  have endPhase : phase c w = flip := by
    unfold phase
    exact ite_eq_left (by omega)
  rw [at_zero,endPhase] at wrap
  have all (i : Fin 2) (h : Fin w) : f i h = f 0 (pos 0) := by
    obtain ⟨j,hj⟩ := (phase c h.val).surjective i
    have eq := walk j h.val h.isLt.le
    rw [hj,show pos h.val = h from Fin.ext (Nat.mod_eq_of_lt h.isLt)] at eq
    rw [← eq]
    fin_cases j
    · rfl
    · exact wrap.symm
  exact fun i j h z => (all i h).trans (all j z).symm

def place (i : Fin 2) (x : Fin w) : Cell 2 w :=
  (i,if i = 0 then x else back x)

def column (z : Cell 2 w) : Fin w := if z.1 = 0 then z.2 else succH z.2

theorem inverse (i : Fin 2) (x : Fin w) : column (place i x) = x := by
  unfold column place
  fin_cases i
  · rfl
  · exact next_back x

theorem cover (z : Cell 2 w) : ∃ i x, place i x = z := by
  rcases z with ⟨i,h⟩
  fin_cases i
  · exact ⟨0,h,rfl⟩
  · exact ⟨1,succH h,Prod.ext rfl ((circle w).symm_apply_apply h)⟩

def ink (e : Fin 3 × Cell 2 w) : Ink 3 :=
  (Equiv.swap 2 (pick (column e.2).val) e.1,false)

theorem next_pair (hw : 6 ≤ w) (i : Fin 2) (h : Fin w) (a : Fin 3) :
    advance (by decide : 2 ≤ 2) (by omega : 3 ≤ w) (rotatePerm (by omega) 2) a (place i h) =
    place (if a = 2 then flip i else i) (succH h) := by
  have back' : back (succH h) = h := (circle w).symm_apply_apply _
  by_cases e : a = 2
  · subst a
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · exact Prod.ext rfl back'.symm
    · have eq : rotatePerm (by omega : 3 ≤ w) 2 (back h) = succH h := by
        have g : succH (back h) = h := next_back h
        apply Fin.ext
        change ((back h).val+2)%w = (h.val+1)%w
        have ne : ((back h).val+1)%w = h.val := congrArg Fin.val g
        rw [← ne,Nat.mod_add_mod]
      simpa [advance, place, flip, cycNext] using eq
  · rw [advance,ite_eq_right e,ite_eq_right e]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · rfl
    · exact Prod.ext rfl ((next_back h).trans back'.symm)

theorem mixed (hw : 6 ≤ w) (odd : w % 2 = 1) :
    Decorated (by decide : 2 ≤ 2) (by omega : 3 ≤ w) (rotatePerm (by omega) 2) 0 := by
  let G := graph (by decide : 2 ≤ 2) (by omega : 3 ≤ w) (rotatePerm (by omega) 2)
  have move (c : Fin 3) (i : Fin 2) (h : Fin w) :
      ∃ e, (G.ends e).1 = place i h ∧ (G.ends e).2 = place (lane c h.val i) (succH h) ∧
        ink e = (c,false) := by
    let σ := Equiv.swap (2 : Fin 3) (pick h.val)
    have swapped : σ 2 = pick h.val := Equiv.swap_apply_left _ _
    have twice : σ (σ c) = c := by
      unfold σ
      generalize pick h.val = b
      fin_cases b <;> fin_cases c <;> rfl
    have test : σ c = 2 ↔ pick h.val = c :=
      ⟨fun e => swapped.symm.trans ((congrArg σ e.symm).trans twice),
        fun e => σ.injective (twice.trans (e.symm.trans swapped.symm))⟩
    refine ⟨(σ c,place i h),rfl,?_,?_⟩
    · change advance (by decide : 2 ≤ 2) (by omega : 3 ≤ w) _ _ _ = _
      rw [next_pair hw]
      unfold lane
      by_cases e : pick h.val = c
      · rw [ite_eq_left e,ite_eq_left (test.mpr e)]
      · rewrite [ite_eq_right e,ite_eq_right (mt test.mp e)]
        rfl
    · change (Equiv.swap 2 (pick (column (place i h)).val) (σ c),false) = _
      rw [inverse]
      exact Prod.ext twice rfl
  refine ⟨ink,?_,?_,?_⟩
  · rintro z ⟨c,b⟩
    obtain ⟨i,h,rfl⟩ := cover z
    cases b
    · obtain ⟨e,he,_,p⟩ := move c i h
      exact ⟨e,.inl ⟨he,p⟩⟩
    · let x := back h
      obtain ⟨j,hj⟩ := (lane c x.val).surjective i
      obtain ⟨e,_,he,p⟩ := move c j x
      rw [hj,show succH x = h from next_back _] at he
      exact ⟨e,.inr ⟨he,by rewrite [p]; rfl⟩⟩
  · intro c f law x y
    obtain ⟨i,h,rfl⟩ := cover x
    obtain ⟨j,t,rfl⟩ := cover y
    refine cyclic hw odd c (fun a z => f (place a z)) ?_ i j h t
    intro a z
    obtain ⟨e,h₁,h₂,p⟩ := move c a z
    have eq : f (G.ends e).1 = f (G.ends e).2 := law e (congrArg Prod.fst p)
    rwa [h₁,h₂] at eq
  · intro c
    let x : Fin w := ⟨c.val,by omega⟩
    refine ⟨x,?_⟩
    change Equiv.swap 2 (pick c.val) 2 = c
    rw [Equiv.swap_apply_left]
    fin_cases c <;> rfl

end Alspach8Reg.Grid.Crossed
