module

public import Alspach8Reg.ThreeLayerRun

@[expose] public section

namespace Alspach8Reg.Grid.Run

open Strip

/-- A partition of the path on the residue classes into nonempty even
intervals, one interval for every labelled copy. -/
structure Blocks (s c : ℕ) where
  a : Fin s → ℕ
  n : Fin s → ℕ
  start_even : ∀ i, a i % 2 = 0
  len_even : ∀ i, n i % 2 = 0
  pos : ∀ i, 0 < n i
  bound : ∀ i, a i + n i < c
  unique : ∀ i j, ∀ t < n i, ∀ u < n j, a i+t = a j+u → i = j
  cover : ∀ p, p+1 < c → ∃ i, ∃ t < n i, a i+t = p

variable {w c s : ℕ}

def splitPath (hc : 5 ≤ c) (odd : c%2 = 1) : Blocks 2 c where
  a i := if i = 0 then 0 else 2
  n i := if i = 0 then 2 else c-3
  start_even := by intro i; split <;> omega
  len_even := by intro i; split <;> omega
  pos := by intro i; split <;> omega
  bound := by intro i; split <;> omega
  unique := by
    intro i j t ht u hu eq
    split_ifs at ht hu eq <;> omega
  cover := by
    intro p hp
    by_cases h : p < 2
    · exact ⟨0,p,h,Nat.zero_add _⟩
    · refine ⟨1,p-2,?_,?_⟩
      · change p-2 < c-3
        omega
      · change 2+(p-2) = p
        omega

namespace Blocks

variable (B : Blocks s c) (hw : 3 ≤ w) (cw : c ≤ w)

abbrev Link := Σ i, Fin (B.n i)

def index (z : B.Link) : ℕ := B.a z.1 + z.2.val

theorem small (z : B.Link) : B.index z + 1 < c := by
  have := B.bound z.1
  unfold index
  omega

theorem one_index : Function.Injective B.index := by
  rintro ⟨i,t⟩ ⟨j,u⟩ eq
  change B.a i + t.val = B.a j + u.val at eq
  have ij := B.unique i j _ t.isLt _ u.isLt eq
  subst j
  have tu : t = u := Fin.ext (Nat.add_left_cancel eq)
  rw [tu]

theorem phase (z : B.Link) : low (B.index z) = low z.2.val := by
  unfold low side index
  rw [Nat.add_mod,B.start_even,zero_add,Nat.mod_mod]

def point (z : B.Link) (b : Bool) : Grid.Cell 3 w :=
  (low z.2.val,height (Nat.lt_of_lt_of_le (by decide : 0 < 3) hw) (if b then B.index z+1 else B.index z))

include cw in
theorem different {z u : B.Link} (e : B.point hw z true = B.point hw u false) : False := by
  have l := B.small z
  have m := B.small u
  have g : height (by omega : 0 < w) (B.index z+1) = height (by omega) (B.index u) :=
    congrArg Prod.snd e
  have eq := congrArg Fin.val g
  rw [height_val _ (by omega : B.index z+1 < w),height_val _ (by omega : B.index u < w)] at eq
  have a : low z.2.val = low u.2.val := congrArg Prod.fst e
  rw [← B.phase z,← B.phase u,← eq] at a
  exact change_row _ a.symm

include cw in
theorem equal {z u : B.Link} (b : Bool) (e : B.point hw z b = B.point hw u b) : z = u := by
  have l := B.small z
  have m := B.small u
  have g : height (by omega : 0 < w) (if b then B.index z+1 else B.index z) =
      height (by omega) (if b then B.index u+1 else B.index u) := congrArg Prod.snd e
  have eq := congrArg Fin.val g
  have lz : (if b then B.index z+1 else B.index z) < w := by split <;> omega
  have lu : (if b then B.index u+1 else B.index u) < w := by split <;> omega
  rw [height_val _ lz,height_val _ lu] at eq
  apply B.one_index
  split_ifs at eq <;> omega

def outer (φ : Equiv.Perm (Fin w)) : Surgery (Grid.Cell 3 w) B.Link where
  next := exterior φ 2
  a z := B.point hw z false
  b z := B.point hw z true
  square _ := true
  distinct := by
    rintro ⟨z,b⟩ ⟨u,d⟩ h
    cases b <;> cases d
    · exact Prod.ext (B.equal hw cw false h) rfl
    · exact (B.different hw cw h.symm).elim
    · exact (B.different hw cw h).elim
    · exact Prod.ext (B.equal hw cw true h) rfl

theorem rise (φ : Equiv.Perm (Fin w)) (j : ℕ) (x : Fin w) :
    exterior φ 2 (low j,x) = (high j,x) := by
  unfold low high
  cases side false j <;> rfl

def trades (φ : Equiv.Perm (Fin w)) :
    Trades (Grid.Cell 3 w) s (fun i => Fin (B.n i)) where
  outer := B.outer hw cw φ
  inner i := rail (lt_of_lt_of_le (B.bound i) cw)
  outside _ := rfl
  inside _ _ := rfl
  corner _ _ := rfl
  along i j := Prod.ext rfl (next_height (by omega : 0 < w) (B.a i+j.val)).symm
  across i j := (rise φ j.val (height (by omega) (B.a i+j.val))).symm
  far i j := (rise φ j.val (height (by omega) (B.a i+j.val+1))).trans
    (Prod.ext rfl (next_height _ _).symm)

end Blocks

end Alspach8Reg.Grid.Run
