module

public import Alspach8Reg.PathChoice

@[expose] public section

namespace Alspach8Reg.Paths

/-- The offsets are in edges. For block j the two available interfaces
are numbered 2j and 2j+1. -/
structure Blocks (w N : ℕ) where
  count : ℕ
  pos : 0 < count
  optimal : count = min ((w-1)/2) ((N-1)/2)
  cut : ℕ → ℕ
  start : cut 0 = 0
  stop : cut count = w-1
  sizes : ∀ j < count, ∃ r : ℕ, 0 < r ∧ cut (j+1) = cut j + 2*r ∧ 2*r ≤ blockMax w N
  balanced : ∀ i < count, ∀ j < count,
    cut (i+1) - cut i ≤ cut (j+1) - cut j + 2
  interfaces : ∀ j < count, 2*j+1 < N-1
  tail : 2*count < N-1 → w < N ∧ ∀ j < count, cut (j+1) = cut j + 2

theorem distribute {w N : ℕ} (hw : 3 ≤ w) (hn : 3 ≤ N) (ow : Odd w) (on' : Odd N) :
    Nonempty (Blocks w N) := by
  obtain ⟨t,ht⟩ := ow
  obtain ⟨u,hu⟩ := on'
  let h := min t u
  have defH : h = min t u := rfl
  have low : 0 < h := by omega
  have ht' : h ≤ t := min_le_left _ _
  have hu' : h ≤ u := min_le_right _ _
  let q := t / h
  let r := t % h
  have div : r + h * q = t := Nat.mod_add_div t h
  have rem : r < h := Nat.mod_lt _ low
  have pos : 0 < q := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad, mul_zero] at div
    omega
  let m := ceilDiv (w - 1) (N - 1)
  have large : w - 1 ≤ m * (N - 1) := le_ceilDiv_mul (by omega)
  have mp : 0 < m := by
    by_contra! bad
    rw [show m = 0 by omega,zero_mul] at large
    omega
  have room : t ≤ h * m := by
    by_cases eq : h = t
    · rw [← eq]
      exact Nat.le_mul_of_pos_right _ mp
    · have e : N - 1 = 2 * h := by omega
      rw [e,← Nat.mul_assoc,Nat.mul_comm m 2,Nat.mul_assoc,Nat.mul_comm m h] at large
      omega
  have maxq : q ≤ m := by
    by_contra! bad
    have le := Nat.mul_le_mul_left h (show m+1 ≤ q by omega)
    rw [Nat.mul_succ] at le
    omega
  have up (j : ℕ) (hj : j < r) : q+1 ≤ m := by
    by_contra! bad
    rw [show q = m by omega] at div
    omega
  let f (j : ℕ) := 2 * (j * q + min j r)
  have inc (j : ℕ) : f (j+1) = f j + 2*q ∨ f (j+1) = f j + 2*(q+1) ∧ j < r := by
    simp only [f, Nat.succ_mul]
    omega
  refine ⟨h,low,by omega,f,by simp [f],?_,?_,?_,?_,?_⟩
  · unfold f
    rw [min_eq_right rem.le]
    omega
  · intro j _
    rcases inc j with he | ⟨he,lt⟩
    · exact ⟨q,pos,he,Nat.mul_le_mul_left 2 maxq⟩
    · exact ⟨q+1,by omega,he,Nat.mul_le_mul_left 2 (up j lt)⟩
  · intro i _ j _
    have := inc i
    have := inc j
    omega
  · intro j hj; omega
  · intro left
    have eq : h = t := by omega
    have one : q = 1 := by
      change t / h = 1
      rw [← eq,Nat.div_self low]
    rw [one,mul_one] at div
    refine ⟨by omega,?_⟩
    intro j _
    have := inc j
    omega

end Alspach8Reg.Paths

namespace Alspach8Reg.Paths

/-- At unit count all s paths are free. At intermediate count the run
reserves t positions and there are s-1 paths left to place. -/
def FreePaths (w s t : ℕ) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X], Fintype.card X = w →
    ∀ (a : Fin s → X) (B : Finset X), B.card ≤ t →
      ∃ f, Placed a (fun _ => ∅) B Finset.univ f

theorem free_paths {w s t : ℕ} (room : 3 * (t + 3 * (s-1)) < w) : FreePaths w s t := by
  intro X _ _ _ size a B bound
  apply pack
  intro i _
  have := forbidden_size (a i) B
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_empty]
  omega

/-- A separate forbidden set of starts is kept for each generator. A
single previously damaged edge excludes the two paths containing that edge. -/
def BlockPaths (w d M : ℕ) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X], Fintype.card X = w →
    ∀ (a : Fin d → X) (j : Fin d) (z : X) (n : ℕ), n ≤ M →
    ∀ damage : Fin d → Finset X, (∀ i, (damage i).card ≤ 2) →
      ∃ f, Placed a damage (block z (a j) n) Finset.univ f

theorem block_paths {w d M : ℕ} (regular : 9*d + 3*M - 13 < w)
    (last : 9*d + M - 4 < w) : BlockPaths w d M := by
  intro X _ _ _ size a j z n le damage loss
  let T := Finset.univ.erase j
  have ct : T.card = d-1 := by simp [T]
  obtain ⟨f,hf⟩ := pack a damage (block z (a j) n) T (by
    intro i hi
    have := Finset.card_pos.mpr (show T.Nonempty from ⟨i,hi⟩)
    have bound := forbidden_size (a i) (block z (a j) n)
    have := block_size z (a j) n
    have := loss i
    omega)
  have fresh : j ∉ T := Finset.notMem_erase j _
  have room : (forbidden (a j) (block z (a j) n)).card + 9*T.card + (damage j).card <
      Fintype.card X := by
    have := j.isLt
    have := same_step z (a j) n
    have := loss j
    omega
  have add := extend hf j fresh room
  rw [show insert j T = Finset.univ from Finset.insert_erase (Finset.mem_univ _)] at add
  exact add

def TailPaths (w d : ℕ) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X], Fintype.card X = w →
    ∀ (a : Fin d → X) (j : Fin d) (first : Finset X) (damage : Fin d → Finset X),
      first.card ≤ 2 → (∀ i, (damage i).card ≤ 2) →
        ∃ z f, z ∉ first ∧ Placed a damage (path z (a j)) Finset.univ f

theorem tail_paths {w d : ℕ} (_wide : 3 ≤ w) (_regular : 9*(d-1)+2 < w)
    (last : 5+9*(d-1)+2 < w) : TailPaths w d := by
  intro X _ _ _ size a j first damage cost loss
  have hp : BlockPaths w d 2 := block_paths (by omega) (by omega)
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show first.card < (Finset.univ : Finset X).card by rw [Finset.card_univ]; omega)
  obtain ⟨f,hf⟩ := hp X size a j z 2 (le_refl _) damage loss
  exact ⟨z,f,hz,by rw [path_block]; exact hf⟩

structure ZeroSeamPlan (w N d : ℕ) : Prop where
  blocks : Nonempty (Blocks w N)
  main : BlockPaths w d (blockMax w N)
  tail : TailPaths w d
  short : w < N → blockMax w N = 2

theorem zero_seam_plan {d w N : ℕ} (hd : 1 ≤ d) (hn : 19 ≤ N)
    (hN : 9*d+1 ≤ N) (hw : 9*d+1 ≤ w) (ow : Odd w) (on' : Odd N) :
    ZeroSeamPlan w N d := by
  obtain ⟨reg,last,a,b,c⟩ := zero_seam_bounds hd hn hN hw
  exact ⟨distribute (by omega) (by omega) ow on',block_paths reg last,
    tail_paths (by omega) a b,c⟩

end Alspach8Reg.Paths
