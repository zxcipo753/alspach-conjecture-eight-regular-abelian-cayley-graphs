module

public import Alspach8Reg.StripTrace
public import Alspach8Reg.Trades

@[expose] public section

namespace Alspach8Reg.Strip

abbrev Cell (X : Type) (d : ℕ) := Fin (d+1) × X

structure Family (X : Type) (s : ℕ) where
  u : Fin s → Fin 3 → X
  sep : Separate u
  step : Fin s → Equiv.Perm X
  first : ∀ i, step i (u i 0) = u i 1
  second : ∀ i, step i (u i 1) = u i 2
  tour : ∀ i, SingleOrbit (step i)

variable {s d : ℕ} {X : Type}

def gate (φ : Equiv.Perm X) (j : Fin (d+1)) : Equiv.Perm X :=
  if j.val < d then Equiv.refl X else φ

def exterior (φ : Equiv.Perm X) (d : ℕ) : Equiv.Perm (Cell X d) where
  toFun z := (Grid.circle _ z.1,gate φ z.1 z.2)
  invFun z := ((Grid.circle _).symm z.1,(gate φ ((Grid.circle _).symm z.1)).symm z.2)
  left_inv := by rintro ⟨j,x⟩; simp
  right_inv := by rintro ⟨j,x⟩; simp

theorem open_step (φ : Equiv.Perm X) (j : Fin d) (x : X) :
    exterior φ d (j.castSucc,x) = (j.succ,x) := by
  apply Prod.ext
  · apply Fin.ext
    exact Nat.mod_eq_of_lt j.succ.isLt
  · change gate φ j.castSucc x = x
    rw [gate, ite_eq_left (show j.castSucc.val < d from j.isLt)]
    rfl

theorem seam_step (φ : Equiv.Perm X) (d : ℕ) (x : X) :
    exterior φ d (Fin.last d,x) = (0,φ x) := by
  apply Prod.ext
  · apply Fin.ext
    exact Nat.mod_self (d+1)
  · change gate φ (Fin.last d) x = φ x
    rw [gate, ite_eq_right (show ¬ (Fin.last d).val < d from lt_irrefl d)]

def start (b : Bool) : Fin 3 := if b then 1 else 0
def stop (b : Bool) : Fin 3 := if b then 2 else 1
def other (b : Bool) : Fin 3 := if b then 0 else 2

namespace Family

variable (P : Family X s) (b : Fin s → Bool)

theorem unique {i j : Fin s} {a c : Fin 3} (e : P.u i a = P.u j c) : i = j ∧ a = c :=
  Prod.mk.inj (show (i,a) = (j,c) from P.sep e)

def vertical (d : ℕ) (i : Fin s) : Equiv.Perm (Cell X d) :=
  Equiv.prodCongr (Equiv.refl _) (P.step i)

def low (i : Fin s) (j : Fin d) := P.u i (start (side (b i) j.val))
def high (i : Fin s) (j : Fin d) := P.u i (stop (side (b i) j.val))

theorem forward (i : Fin s) (j : Fin d) : P.step i (P.low b i j) = P.high b i j := by
  unfold low high
  cases side (b i) j.val
  · exact P.first _
  · exact P.second _

def horizontal (φ : Equiv.Perm X) (d : ℕ) : Surgery (Cell X d) (Σ _i : Fin s, Fin d) where
  next := exterior φ d
  a z := (z.2.castSucc,P.low b z.1 z.2)
  b z := (z.2.castSucc,P.high b z.1 z.2)
  square _ := true
  distinct := by
    rintro ⟨⟨i,j⟩,a⟩ ⟨⟨l,t⟩,c⟩ h
    let index (i : Fin s) (j : Fin d) (a : Bool) :=
      if a then stop (side (b i) j.val) else start (side (b i) j.val)
    have eq : (j.castSucc,P.u i (index i j a)) = (t.castSucc,P.u l (index l t c)) := by
      cases a <;> cases c <;> exact h
    obtain ⟨e,g⟩ := Prod.mk.inj eq
    have jt : j = t := Fin.castSucc_inj.mp e
    subst t
    obtain ⟨rfl,he⟩ := P.unique g
    have diff : ∀ v a c : Bool, (if a then stop v else start v) =
        (if c then stop v else start v) → a = c := by decide
    exact Prod.ext rfl (diff _ _ _ he)

def fibre (d : ℕ) (i : Fin s) : Surgery (Cell X d) (Fin d) where
  next := P.vertical d i
  a j := (j.castSucc,P.low b i j)
  b j := (j.succ,P.low b i j)
  square _ := true
  distinct := by
    rintro ⟨j,a⟩ ⟨t,c⟩ h
    have diff (j t : Fin d) (e : (j.castSucc,P.low b i j) = (t.succ,P.low b i t)) : False := by
      obtain ⟨eq,val⟩ := Prod.mk.inj e
      have jt : j.val = t.val+1 := congrArg Fin.val eq
      unfold low at val
      have g := (P.unique val).2
      rw [jt] at g
      exact alternate_side (b i) t.val
        ((by decide : ∀ x y : Bool, start x = start y → x = y) _ _ g)
    cases a <;> cases c
    · exact Prod.ext (Fin.ext (congrArg (fun p : Cell X d => p.1.val) h)) rfl
    · exact (diff j t h).elim
    · exact (diff t j h.symm).elim
    · exact Prod.ext (Fin.ext (Nat.succ.inj (congrArg (fun p : Cell X d => p.1.val) h))) rfl

def trades (φ : Equiv.Perm X) (d : ℕ) : Trades (Cell X d) s (fun _ => Fin d) where
  outer := P.horizontal b φ d
  inner := P.fibre b d
  outside _ := rfl
  inside _ _ := rfl
  corner _ _ := rfl
  along i j := Prod.ext rfl (P.forward b i j).symm
  across i j := (open_step φ j (P.low b i j)).symm
  far i j := (open_step φ j (P.high b i j)).trans (Prod.ext rfl (P.forward b i j).symm)

end Family

end Alspach8Reg.Strip
