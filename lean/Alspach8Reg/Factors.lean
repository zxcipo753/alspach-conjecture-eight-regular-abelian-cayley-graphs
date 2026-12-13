module

public import Alspach8Reg.LocalSurgery

@[expose] public section

namespace Alspach8Reg

variable {V E : Type} [Fintype V] {k : ℕ}

def SingleOrbit (p : Equiv.Perm V) : Prop :=
  ∀ f : V → ℤ, (∀ x, f (p x) = f x) → ∀ x y, f x = f y

namespace SingleOrbit

theorem return_time (p : Equiv.Perm V) (x : V) : ∃ n : ℕ, 0 < n ∧ p^[n] x = x := by
  let t (i : Fin (Fintype.card V + 1)) := p^[i.val] x
  have hi : ¬ Function.Injective t := by
    intro h
    have l := Fintype.card_le_of_injective t h
    rw [Fintype.card_fin] at l
    omega
  unfold Function.Injective at hi
  push Not at hi
  obtain ⟨i, j, he, hn⟩ := hi
  have aux (a b : ℕ) (hab : a < b) (h : p^[a] x = p^[b] x) :
      ∃ n : ℕ, 0 < n ∧ p^[n] x = x := by
    refine ⟨b - a, by omega, (p.injective.iterate a) ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab.le, h]
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => hn (Fin.ext e)) with h | h
  · exact aux i.val j.val h he
  · exact aux j.val i.val h he.symm

theorem enumerate {p : Equiv.Perm V} (h : SingleOrbit p) (x : V)
    (hn : 0 < Fintype.card V) :
    ∃ t : Fin (Fintype.card V) → V, Function.Bijective t ∧
      ∀ i, t (cycNext hn i) = p (t i) := by
  classical
  let n := Nat.find (return_time p x)
  have period : 0 < n ∧ p^[n] x = x := Nat.find_spec (return_time p x)
  let t (i : Fin n) := p^[i.val] x
  have injective : Function.Injective t := by
    have aux (a b : ℕ) (lt : a < b) (small : b < n) (eq : p^[a] x = p^[b] x) : False := by
      have ret : p^[b - a] x = x := by
        apply p.injective.iterate a
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le lt.le, eq]
      have l : n ≤ b - a := Nat.find_min' (return_time p x) ⟨by omega, ret⟩
      omega
    intro i j hij
    rcases lt_trichotomy i.val j.val with l | l | l
    · exact (aux i.val j.val l j.isLt hij).elim
    · exact Fin.ext l
    · exact (aux j.val i.val l i.isLt hij.symm).elim
  have step (i : Fin n) : t (cycNext period.1 i) = p (t i) := by
    change p^[(i.val + 1) % n] x = p (p^[i.val] x)
    rw [← Function.iterate_succ_apply' p]
    by_cases l : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt l]
    · rw [show i.val + 1 = n by omega, Nat.mod_self, show i.val.succ = n by omega, period.2]
      rfl
  let mem (z : V) : Prop := ∃ i, t i = z
  have move (z : V) : mem (p z) ↔ mem z := by
    constructor
    · rintro ⟨i, hi⟩
      by_cases h0 : i.val = 0
      · let j : Fin n := ⟨n - 1, by omega⟩
        have e : cycNext period.1 j = i := by
          apply Fin.ext
          change (n - 1 + 1) % n = i.val
          rw [Nat.sub_add_cancel period.1, Nat.mod_self, h0]
        exact ⟨j, p.injective ((step j).symm.trans (e.symm ▸ hi))⟩
      · let j : Fin n := ⟨i.val - 1, by omega⟩
        have e : cycNext period.1 j = i := by
          apply Fin.ext
          change (i.val - 1 + 1) % n = i.val
          rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt i.isLt]
        exact ⟨j, p.injective ((step j).symm.trans (e.symm ▸ hi))⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, step i⟩
  have onto : Function.Surjective t := by
    intro z
    have hx : mem x := ⟨⟨0, period.1⟩, rfl⟩
    have eq := h (fun v => if mem v then 1 else 0) (by intro y; simp only [move]) z x
    by_contra g
    have bad : ¬ mem z := g
    simp [bad, hx] at eq
  have eq : n = Fintype.card V := (Fintype.card_fin n).symm.trans
    (Fintype.card_congr (Equiv.ofBijective t ⟨injective, onto⟩))
  let e := finCongr eq.symm
  refine ⟨fun i => t (e i), (show Function.Bijective t from ⟨injective, onto⟩).comp e.bijective, ?_⟩
  intro i
  have he : e (cycNext hn i) = cycNext period.1 (e i) := by
    apply Fin.ext
    change (i.val + 1) % Fintype.card V = (i.val + 1) % n
    exact congrArg (fun m => (i.val + 1) % m) eq.symm
  dsimp only
  rw [he, step]

end SingleOrbit

/-- A simultaneous orientation of the final factors. The edge bijection is on
coloured tails. Connectivity is checked by arbitrary invariant labels. -/
structure FactorPlan (G : EdgeIdGraph V E) (k : ℕ) where
  next : Fin k → Equiv.Perm V
  edge : Fin k × V ≃ E
  uses : ∀ c x, G.Uses x (next c x) (edge (c, x))
  connected : ∀ c, SingleOrbit (next c)

theorem FactorPlan.tours {G : EdgeIdGraph V E} (P : FactorPlan G k)
    (hn : 2 ≤ Fintype.card V) : HasEdgeIdKHamiltonDecomp G k := by
  have nonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x⟩ := nonempty
  choose t ht step using fun c => (P.connected c).enumerate x (by omega)
  refine ⟨hn, t, fun c i => P.edge (c, t c i), ht, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c, i⟩ ⟨d, j⟩ h
    have he : (c, t c i) = (d, t d j) := P.edge.injective h
    obtain ⟨rfl, g⟩ := Prod.mk.inj he
    exact Prod.ext rfl ((ht c).1 g)
  · intro a
    obtain ⟨⟨c, y⟩, rfl⟩ := P.edge.surjective a
    obtain ⟨i, rfl⟩ := (ht c).2 y
    exact ⟨(c, i), rfl⟩
  · intro c i
    rw [step]
    exact P.uses c _

end Alspach8Reg
