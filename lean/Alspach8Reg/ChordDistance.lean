module

public import Alspach8Reg.PrimitiveRing

@[expose] public section

namespace Alspach8Reg.Grid

variable {w r : ℕ}

def progression (hw : 6 ≤ w) (r n : ℕ) : Fin w := ⟨(r*n)%w,Nat.mod_lt _ (by omega)⟩

theorem progression_step (hw : 6 ≤ w) (r n : ℕ) :
    rotatePerm (by omega : 3 ≤ w) r (progression hw r n) = progression hw r (n+1) := by
  apply Fin.ext
  change ((r*n)%w+r)%w = (r*(n+1))%w
  rw [Nat.mul_succ,Nat.mod_add_mod]

theorem progression_inj (hw : 6 ≤ w) (cop : Nat.Coprime w r) {a b : ℕ} (ha : a < w)
    (hb : b < w) (h : progression hw r a = progression hw r b) : a = b := by
  have e : (⟨a,ha⟩ : Fin w) = ⟨b,hb⟩ := (Strip.rotation_indices (by omega) cop).1 h
  exact congrArg Fin.val e

theorem short_chord (hw : 6 ≤ w) (small : 2*r ≤ w) (cop : Nat.Coprime w r) :
    (r = 2 ∧ w % 2 = 1) ∨
    ∃ d : ℕ, 0 < d ∧ 2*d+1 < w ∧ ∀ t : ℕ, ∃ a : Fin w,
      SameUndirEdge a (succH a) (progression hw r t) (progression hw r (t+d)) := by
  obtain ⟨i,hi⟩ := (Strip.rotation_indices (by omega : 3 ≤ w) cop).2 ⟨1,by omega⟩
  let n := i.val
  have inv : (r*n)%w = 1 := congrArg Fin.val hi
  have pos : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega,mul_zero,Nat.zero_mod] at inv
    omega
  have lt : n < w := i.isLt
  have unit (t : ℕ) : succH (progression hw r t) = progression hw r (t+n) := by
    apply Fin.ext
    change ((r*t)%w+1)%w = (r*(t+n))%w
    rw [Nat.mul_add,Nat.add_mod (r*t) (r*n),inv]
  have full (t : ℕ) : progression hw r (t+w) = progression hw r t := by
    apply Fin.ext
    change (r*(t+w))%w = (r*t)%w
    rw [Nat.mul_add,Nat.mul_comm r w,Nat.add_mul_mod_self_left]
  have twice : (r*(2*n))%w = 2 := by
    rw [two_mul,Nat.mul_add,Nat.add_mod,inv,Nat.mod_eq_of_lt (by omega : 1+1 < w)]
  by_cases h : 2*n+1 < w
  · exact .inr ⟨n,pos,h,fun t => ⟨_,.inl ⟨rfl,unit t⟩⟩⟩
  by_cases h' : 2*(w-n)+1 < w
  · right
    refine ⟨w-n,by omega,h',fun t => ⟨progression hw r (t+(w-n)),.inr ⟨rfl,?_⟩⟩⟩
    rw [unit,show t+(w-n)+n = t+w by omega,full]
  left
  have low : w < 2*n := by
    by_contra! le
    rcases (show w = 2*n ∨ 2*n+1 = w by omega) with he | he
    · rw [← he] at twice
      simp at twice
    · have z : (r*(2*n+1))%w = 0 := by rw [he]; simp
      rw [Nat.mul_succ,Nat.add_mod,twice,Nat.mod_eq_of_lt (by omega : r < w),
        Nat.mod_eq_of_lt (by omega : 2+r < w)] at z
      omega
  have eq : 2*n = 1+w := by omega
  have e := congrArg Fin.val (full 1)
  change (r*(1+w))%w = (r*1)%w at e
  rw [← eq,twice,mul_one,Nat.mod_eq_of_lt (by omega : r < w)] at e
  exact ⟨e.symm,by omega⟩

def tip (a : Fin 2 → Fin w) (z : Fin 2 × Bool) :=
  if z.2 then succH (a z.1) else a z.1

structure Chords (φ : Equiv.Perm (Fin w)) where
  a : Fin 2 → Fin w
  separate : Function.Injective (tip a)
  reconnect : ∀ f : Fin w → ℤ,
    (∀ x, (∀ i, x ≠ a i ∧ x ≠ succH (a i)) → f (φ x) = f x) →
    (∀ i, f (a i) = f (succH (a i)) ∧ f (φ (a i)) = f (φ (succH (a i)))) →
    ∀ x, f (φ x) = f x

theorem chord_pair (hw : 6 ≤ w) (cop : Nat.Coprime w r)
    {d : ℕ} (pos : 0 < d) (room : 2*d+1 < w)
    (adj : ∀ t : ℕ, ∃ a : Fin w,
      SameUndirEdge a (succH a) (progression hw r t) (progression hw r (t+d))) :
    Nonempty (Chords (rotatePerm (by omega : 3 ≤ w) r)) := by
  let φ := rotatePerm (by omega : 3 ≤ w) r
  let p := progression hw r
  let t (i : Fin 2) := if i = 0 then 0 else d+1
  choose a ha using fun i => adj (t i)
  have lo (i) : t i + d < w := by unfold t; split <;> omega
  have inj {i j : Fin 2} (diff : i ≠ j) {x y : ℕ}
      (x1 : t i ≤ x) (x2 : x ≤ t i+d) (y1 : t j ≤ y) (y2 : y ≤ t j+d) :
      p x ≠ p y := by
    intro eq
    have same := progression_inj hw cop (x2.trans_lt (lo i)) (y2.trans_lt (lo j)) eq
    unfold t at x1 x2 y1 y2
    split_ifs at x1 x2 y1 y2 <;> omega
  have ends (i b) : tip a (i,b) = p (t i) ∨ tip a (i,b) = p (t i+d) := by
    cases b
    · exact (ha i).imp And.left And.left
    · exact (ha i).elim (fun h => .inr h.2) (fun h => .inl h.2)
  refine ⟨a,?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ eq
    by_cases diff : i ≠ j
    · have neq {x y} (ep : tip a (i,b) = p x) (eg : tip a (j,c) = p y)
          (lx : t i ≤ x) (hx : x ≤ t i+d) (ly : t j ≤ y) (hy : y ≤ t j+d) : False :=
        inj diff lx hx ly hy (ep.symm.trans (eq.trans eg))
      rcases ends i b with e | e <;> rcases ends j c with g | g <;>
        exact (neq e g (by omega) (by omega) (by omega) (by omega)).elim
    have same : i = j := not_not.mp diff
    subst j
    have ne : a i ≠ succH (a i) := cycNext_ne (by omega) _
    cases b <;> cases c
    · rfl
    · exact (ne eq).elim
    · exact (ne eq.symm).elim
    · rfl
  · intro f fixed caps
    have arc (i : Fin 2) (n : ℕ) (hn : n < d) : f (p (t i+n+1)) = f (φ (p (t i))) := by
      induction n with
      | zero => exact congrArg f (progression_step hw r (t i)).symm
      | succ n ih =>
        let z := t i + (n+1)
        have inside (j : Fin 2) (b : Bool) : p z ≠ tip a (j,b) := by
          intro eq
          have left : t i < z := by unfold z; omega
          have right : z < t i+d := by unfold z; omega
          rcases ends j b with e | e
          · have h := progression_inj hw cop (right.trans (lo i)) (by have := lo j; omega) (eq.trans e)
            by_cases diff : i ≠ j
            · exact inj diff (y := t j) left.le right.le le_rfl (by omega) (eq.trans e)
            · have : i = j := not_not.mp diff
              subst j; omega
          · have h := progression_inj hw cop (right.trans (lo i)) (lo j) (eq.trans e)
            by_cases diff : i ≠ j
            · exact inj diff (y := t j+d) left.le right.le (by omega) le_rfl (eq.trans e)
            · have : i = j := not_not.mp diff
              subst j; omega
        have h : f (φ (p z)) = f (p z) := fixed _ (fun j => ⟨inside j false,inside j true⟩)
        exact (congrArg f (progression_step hw r z).symm).trans (h.trans (ih (by omega)))
    have both (i) : f (φ (a i)) = f (a i) ∧ f (φ (succH (a i))) = f (succH (a i)) := by
      have e := arc i (d-1) (by omega)
      rw [show t i+(d-1)+1 = t i+d by omega] at e
      have h : f (a i) = f (succH (a i)) ∧ f (φ (a i)) = f (φ (succH (a i))) := caps i
      have g : SameUndirEdge (a i) (succH (a i)) (p (t i)) (p (t i+d)) := ha i
      rcases g with ⟨u,v⟩ | ⟨u,v⟩ <;> rw [v,u] at h ⊢ <;> omega
    intro x
    by_cases h : ∀ i, x ≠ a i ∧ x ≠ succH (a i)
    · exact fixed x h
    obtain ⟨i,hi⟩ := not_forall.mp h
    by_cases he : x = a i
    · rw [he]; exact (both i).1
    have he' : x = succH (a i) := Classical.byContradiction fun e => hi ⟨he,e⟩
    rw [he']; exact (both i).2

end Alspach8Reg.Grid
