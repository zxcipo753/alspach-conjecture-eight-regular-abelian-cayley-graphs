module

public import Alspach8Reg.Bounds
public import Alspach8Reg.PrimitiveBundle

@[expose] public section

namespace Alspach8Reg

open Pools

variable {w N d : ℕ}

/-- A reservation is on the base order alone. Later choices of height frames
do not change the column sets that are available. -/
def Reservation (N d p b : ℕ) : Prop :=
  ∀ (orders : Fin d → Equiv.Perm (Fin N)) (B : Finset (Fin N)), B.card ≤ b →
    ∃ R : Fin d → Pool (Fin N),
      (∀ i, R i ⊆ Finset.univ.image (triple (orders i)) ∧
        (R i).card = p ∧ Disjoint (support (R i)) B) ∧
      ∀ i j, i ≠ j → Disjoint (support (R i)) (support (R j))

theorem reserve_columns {p b : ℕ} (h : b + 3 * p * (d - 1) + p ≤ N / 3) :
    Reservation N d p b := by
  intro orders B hb
  obtain ⟨R, hr, sep, _⟩ := reserve (fun i => Finset.univ.image (triple (orders i)))
    (fun i => (triple_pool _).1) B p Finset.univ (by
      intro i _
      rw [(triple_pool _).2, Finset.card_univ, Fintype.card_fin]
      omega)
  exact ⟨R, fun i => hr i (Finset.mem_univ _),
    fun i j => sep i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

def NeedsRouting {k w N : ℕ} (B : RotationBundle k w N) : Prop :=
  (¬ ∀ i, B.count i = 1) ∧ ¬ B.LoneThree

def PoolRouting : Prop :=
  ∀ d w N : ℕ, 1 ≤ d → 11 ≤ w → Odd w → Odd N →
    3 * (pieceLength w + 1) < w → Reservation N d (pieces w) 3 →
      ∀ B : RotationBundle (d + 2) w N, NeedsRouting B → Nonempty (FactorPlan B.graph (d + 2))

theorem PoolRouting.apply_all (route : PoolRouting) (hd : 1 ≤ d) (hw : 11 ≤ w)
    (ow : Odd w) (on' : Odd N) (room : 3 * (pieceLength w + 1) < w)
    (reserved : Reservation N d (pieces w) 3) (B : RotationBundle (d+2) w N) :
    Nonempty (FactorPlan B.graph (d+2)) := by
  by_cases h : ∀ i, B.count i = 1
  · exact B.primitive (by omega) h
  by_cases three : B.LoneThree
  · exact B.lone_three (by omega) three
  exact route d w N hd hw ow on' room reserved B ⟨h,three⟩

theorem RotationBundle.realize {k : ℕ} (B : RotationBundle k w N) (p : Nonempty (FactorPlan B.graph k)) :
    HasEdgeIdKHamiltonDecomp B.graph k := by
  obtain ⟨P⟩ := p
  apply P.tours
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact le_trans (by decide : 2 ≤ 3 * 3) (Nat.mul_le_mul B.columns B.width)

theorem lem_pools (route : PoolRouting) (hd : 1 ≤ d) (hw : 11 ≤ w) (ow : Odd w) (on' : Odd N)
    (budget : 3 + 3 * pieces w * (d - 1) + pieces w ≤ N / 3) :
    HasRotationBundleDecomp (d + 2) w N :=
  fun B => B.realize (route.apply_all hd hw ow on' (phase_room w (by omega)) (reserve_columns budget) B)

theorem reserve_last_two {p b K : ℕ} (hd : 2 ≤ d) (hk : p+3 ≤ K)
    (room : b + 3*p*(d-2) + K ≤ N/3)
    (count : K * Nat.choose (K-3) p > (p-1) * Nat.choose K p) :
    Reservation N d p b := by
  intro orders B hb
  let pool (c : Fin d) := Finset.univ.image (triple (orders c))
  have packed (c) : Packed (pool c) := (triple_pool _).1
  have card (c) : (pool c).card = N/3 := (triple_pool _).2
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have ne : i ≠ j := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let s := (Finset.univ.erase i).erase j
  have size : s.card = d-2 := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨R,hr,apart,cost⟩ := reserve pool packed B p s (by
    intro c _
    rw [card]
    have le := Nat.mul_le_mul_left (3*p) (show s.card-1 ≤ d-2 by omega)
    omega)
  let used := B ∪ s.biUnion fun c => support (R c)
  have available : used.card + K ≤ N/3 := by
    have bound := Finset.card_union_le B (s.biUnion fun c => support (R c))
    rw [size] at cost
    unfold used
    omega
  have ready (c) : ∃ T, T ⊆ pool c ∧ T.card = K ∧ Packed T ∧
      ∀ t ∈ T, Disjoint t used := by
    obtain ⟨T,sub,len,dis⟩ := trim (packed c) used (p := K) (by rwa [card])
    refine ⟨T,sub,len,⟨?_,?_⟩,dis⟩
    · exact fun t ht => (packed c).1 t (sub ht)
    · exact fun t ht u hu => (packed c).2 t (sub ht) u (sub hu)
  obtain ⟨S,si,cs,ps,ds⟩ := ready i
  obtain ⟨T,tj,ct,pt,dt⟩ := ready j
  obtain ⟨P,Q,sp,tq,cp,cq,pq⟩ := expectation ps pt cs ct count
  have dp : Disjoint (support P) used := separated fun t ht => ds t (sp ht)
  have dq : Disjoint (support Q) used := separated fun t ht => dt t (tq ht)
  let F (c) := if c = i then P else if c = j then Q else R c
  have fi : F i = P := ite_eq_left rfl
  have fj : F j = Q := by simp [F,ne.symm]
  have old (c) (h : c ∈ s) : F c = R c := by
    simp only [s,Finset.mem_erase] at h
    simp [F,h.1,h.2.1]
  have sub (c) (h : c ∈ s) : support (R c) ⊆ used :=
    fun _ hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,h,hx⟩)
  have cases' (c) : c = i ∨ c = j ∨ c ∈ s := by
    simp only [s,Finset.mem_erase,Finset.mem_univ]
    tauto
  refine ⟨F,?_,?_⟩
  · intro c
    rcases cases' c with h | h | h
    · rw [h,fi]; exact ⟨sp.trans si,cp,dp.mono_right Finset.subset_union_left⟩
    · rw [h,fj]; exact ⟨tq.trans tj,cq,dq.mono_right Finset.subset_union_left⟩
    · rw [old c h]; exact hr c h
  · intro u v diff
    rcases cases' u with a | a | a <;> rcases cases' v with g | g | g
    · exact (diff (a.trans g.symm)).elim
    · rw [a,g,fi,fj]; exact pq
    · rw [a,fi,old v g]; exact dp.mono_right (sub v g)
    · rw [a,g,fi,fj]; exact pq.symm
    · exact (diff (a.trans g.symm)).elim
    · rw [a,fj,old v g]; exact dq.mono_right (sub v g)
    · rw [g,fi,old u a]; exact (dp.mono_right (sub u a)).symm
    · rw [g,fj,old u a]; exact (dq.mono_right (sub u a)).symm
    · rw [old u a,old v g]; exact apart u a v g diff

theorem lem_pools_refined (route : PoolRouting) (hd : 2 ≤ d) (hw : 11 ≤ w)
    (ow : Odd w) (on' : Odd N) {K : ℕ} (hk : pieces w + 3 ≤ K)
    (room : 3 + 3 * pieces w * (d-2) + K ≤ N/3)
    (count : K * Nat.choose (K-3) (pieces w) >
      (pieces w-1) * Nat.choose K (pieces w)) : HasRotationBundleDecomp (d+2) w N :=
  fun B => B.realize (route.apply_all (by omega) hw ow on' (phase_room w (by omega))
    (reserve_last_two hd hk room count) B)

theorem octic_odd_pools (route : PoolRouting) (hw : 11 ≤ w) (ow : Odd w)
    (on' : Odd N) (hn : 77 ≤ N) : HasRotationBundleDecomp 4 w N := by
  have bound : pieces w ≤ 7 := by
    by_cases h : w = 15
    · subst w; exact le_refl 7
    · exact (piece_count hw ow h).trans (by decide)
  by_cases few : pieces w ≤ 5
  · exact lem_pools route (by decide : 1 ≤ 2) hw ow on' (by omega)
  rcases (show pieces w = 6 ∨ pieces w = 7 by omega) with eq | eq
  · exact lem_pools_refined route (by decide : 2 ≤ 2) hw ow on'
      (by omega : pieces w + 3 ≤ 19) (by omega) (by rw [eq]; exact sharp_counts.2.1)
  · exact lem_pools_refined route (by decide : 2 ≤ 2) hw ow on'
      (by omega : pieces w + 3 ≤ 22) (by omega) (by rw [eq]; exact sharp_counts.2.2)

end Alspach8Reg

namespace Alspach8Reg

open Pools

variable {k w N d : ℕ}

def LargeRange (k w N : ℕ) : Prop :=
  60 * (k - 2) ≤ N ∨ ((∃ e : ℕ, w = 2 ^ e) ∧ 42 * (k - 2) ≤ N) ∨
    k = 4 ∧ (77 ≤ N ∨ Even w ∧ 75 ≤ N)

def LargeBase : Prop :=
  ∀ k w N, 3 ≤ k → 3 ≤ w → LargeRange k w N → HasRotationBundleDecomp k w N

def EvenCount (B : RotationBundle k w N) : Prop := ∃ c, Even (B.count c)

/-- Remaining geometric schedule constructions. These are independent of
the bounded octic catalogues. -/
structure RotationRouting : Prop where
  evenRoot : ∀ k w N, 3 ≤ k → LargeRange k w N → ∀ B : RotationBundle k w N, EvenCount B →
    (10 ≤ w → Even w → ceilDiv (w - 2) (2 * (w / 8)) ≤ 6) →
    (10 ≤ w → (∃ e : ℕ, w = 2 ^ e) → ceilDiv (w - 2) (2 * (w / 8)) ≤ 4) →
    Nonempty (FactorPlan B.graph k)
  pools : PoolRouting
  oddRoot : ∀ d w N, 1 ≤ d → 11 ≤ w → Odd w → Even N → 60 * d ≤ N →
    Reservation N d (pieces w) 4 → 3 * (pieceLength w + 1) < w →
    ∀ B : RotationBundle (d + 2) w N, ¬ EvenCount B → NeedsRouting B → Nonempty (FactorPlan B.graph (d + 2))
  evenWidth : ∀ d w N, 1 ≤ d → Even w → 60 * d ≤ N →
    (10 ≤ w → Reservation N d 3 4 ∧ ceilDiv (w / 2 - 1) (pieceLength w) ≤ 3) →
    ∀ B : RotationBundle (d + 2) w N, ¬ EvenCount B → NeedsRouting B → Nonempty (FactorPlan B.graph (d + 2))
  sweep : ∀ d w N, 1 ≤ d → Odd w → 60 * d ≤ N →
    (w ≤ 9 ∨ w = 15) →
    2 * (w + 1 + (if w = 3 then 6 else 2) * ((w - 1) * d - 1)) < N →
    ∀ B : RotationBundle (d + 2) w N, NeedsRouting B → Nonempty (FactorPlan B.graph (d + 2))
  octic : ∀ w N, (77 ≤ N ∨ Even w ∧ 75 ≤ N) →
    (w < 11 ∨ Even w ∨ Even N) → ∀ B : RotationBundle 4 w N,
    ¬ EvenCount B → NeedsRouting B → Nonempty (FactorPlan B.graph 4)

theorem odd_count_power {e : ℕ} (B : RotationBundle k (2 ^ e) N)
    (odd : ¬ EvenCount B) (i : Fin (k - 1)) : B.count i = 1 := by
  have hd : B.count i ∣ 2 ^ e := Nat.gcd_dvd_left _ _
  by_contra h
  have hp := Nat.minFac_prime h
  have hdiv : (B.count i).minFac ∣ 2 ^ e := dvd_trans (Nat.minFac_dvd _) hd
  have eq := (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdiv)
  have two := eq.resolve_left hp.ne_one
  have fact := Nat.minFac_dvd (B.count i)
  rw [two] at fact
  exact odd ⟨i, even_iff_two_dvd.mpr fact⟩

theorem general_range (route : RotationRouting) (hd : 1 ≤ d) (hw : 3 ≤ w)
    (big : 60 * d ≤ N) (B : RotationBundle (d + 2) w N) (odd : ¬ EvenCount B) (nonprim : NeedsRouting B) :
    Nonempty (FactorPlan B.graph (d + 2)) := by
  rcases Nat.even_or_odd w with ew | ow
  · refine route.evenWidth d w N hd ew big ?_ B odd nonprim
    intro h
    obtain ⟨p, room⟩ := even_pool_budget h hd big
    exact ⟨reserve_columns (by norm_num; omega), p⟩
  by_cases h : 11 ≤ w ∧ (w ≠ 15 ∨ d ≤ 10)
  · have room := pool_budget hd h.1 ow big h.2
    rcases Nat.even_or_odd N with en | on'
    · exact route.oddRoot d w N hd h.1 ow en big (reserve_columns room)
        (phase_room w (by omega)) B odd nonprim
    · exact route.pools d w N hd h.1 ow on' (phase_room w (by omega))
        (reserve_columns (by omega)) B nonprim
  obtain ⟨a, ha⟩ := ow
  have small : w = 3 ∨ w = 5 ∨ w = 7 ∨ w = 9 ∨ w = 15 ∧ 10 < d := by omega
  exact route.sweep d w N hd ⟨a, ha⟩ big (by omega) (small_sweep hd big small) B nonprim

theorem large_base_rotation_lift (route : RotationRouting) : LargeBase := by
  classical
  intro k w N hk hw range B
  by_cases h : EvenCount B
  · exact B.realize (route.evenRoot k w N hk range B h (fun hw ew => even_pieces hw ew)
      (fun hw pw => power_pieces hw pw))
  by_cases unit : ∀ i, B.count i = 1
  · exact B.realize (B.primitive (by omega) unit)
  by_cases three : B.LoneThree
  · exact B.realize (B.lone_three (by omega) three)
  have remaining : NeedsRouting B := ⟨unit,three⟩
  rcases range with big | ⟨⟨e, rfl⟩, _⟩ | ⟨rfl, bound⟩
  · obtain ⟨d, hd⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
    subst k
    exact B.realize (general_range route (by omega) hw (by simpa using big) B h remaining)
  · exact (unit (odd_count_power B h)).elim
  · by_cases minor : w < 11 ∨ Even w ∨ Even N
    · exact B.realize (route.octic w N bound minor B h remaining)
    have ow := (Nat.even_or_odd w).resolve_left (fun a => minor (.inr (.inl a)))
    have on' := (Nat.even_or_odd N).resolve_left (fun a => minor (.inr (.inr a)))
    have w' : 11 ≤ w := le_of_not_gt fun a => minor (.inl a)
    have n' : 77 ≤ N := bound.resolve_right (fun a => minor (.inr (.inl a.1)))
    exact octic_odd_pools route.pools w' ow on' n' B

end Alspach8Reg
