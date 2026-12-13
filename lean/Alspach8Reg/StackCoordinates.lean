module

public import Alspach8Reg.PrimeBounds

@[expose] public section

namespace Alspach8Reg

variable {A : Type} [AddCommGroup A] [Fintype A] {k : ℕ}

theorem InCycle.of_coincident {x y : A} (h : Coincident x y) : InCycle x y := by
  rcases h with he | he
  · rw [he]; exact .refl _
  · have hxy : -x = y := by rw [he, neg_neg]
    rw [← hxy]
    exact (cyclicSubgroup x).neg_mem (show x ∈ cyclicSubgroup x from InCycle.refl x)

theorem stack_of_double (L : LabelledOrdinaryCayley A 3) (h : ProperDouble L) :
    ∃ i, Minimum L i ∧ OneOutside L i := by
  obtain ⟨i, j, l, ij, il, jl, same, _, ng⟩ := h
  have inc := InCycle.of_coincident same
  have rev := InCycle.of_coincident same.symm
  have options (z : Fin 3) (hz : z ≠ l) : z = i ∨ z = j := by omega
  obtain ⟨u, hu⟩ := outside_exists L i ng
  have eq : u = l := by
    by_contra hne
    rcases options u hne with he | he
    · rw [he] at hu; exact hu (InCycle.refl _)
    · rw [he] at hu; exact hu inc
  subst u
  refine ⟨i, ?_, l, hu, ?_⟩
  · intro z hz
    rcases options z (fun he => hu (he ▸ hz)) with he | he
    · rw [he]; exact .refl _
    · rw [he]; exact rev
  · intro z hz
    rcases options z hz with he | he
    · rw [he]; exact .refl _
    · rw [he]; exact inc

theorem cycle_size (x : A) [Fintype ↥(cyclicSubgroup x)] :
    Fintype.card ↥(cyclicSubgroup x) = addOrderOf x := by
  let f (i : Fin (addOrderOf x)) : ↥(cyclicSubgroup x) := ⟨orbit x i, i.val, rfl⟩
  have h : Function.Bijective f := by
    constructor
    · intro i j e
      exact orbit_injective x (congrArg Subtype.val e)
    · intro a
      obtain ⟨i, hi⟩ := InCycle.to_orbit (show InCycle x a.val from a.property)
      exact ⟨i, Subtype.ext hi⟩
  exact (Fintype.card_congr (Equiv.ofBijective f h)).symm.trans (Fintype.card_fin _)

theorem full_in_subgroup {x : A} [Fintype ↥(cyclicSubgroup x)] (a : ↥(cyclicSubgroup x))
    (h : InCycle a.val x) : Generates a := by
  apply generates_of_multiples
  intro z
  obtain ⟨n, hn⟩ := h.trans (show InCycle x z.val from z.property)
  refine ⟨n, Subtype.ext ?_⟩
  change (cyclicSubgroup x).subtype (n • a) = z.val
  rw [map_nsmul]
  exact hn

/-- The one exterior mark enumerates the quotient. This also identifies
the return displacement in the original group without choosing a section. -/
theorem stack_return (L : LabelledOrdinaryCayley A k) {i j : Fin k}
    (out : ¬ InCycle (L.dirs i) (L.dirs j))
    (inside : ∀ a, a ≠ j → InCycle (L.dirs i) (L.dirs a))
    (hk : 4 ≤ max k 4) (rough : Rough (Fintype.card A) (max k 4)) :
    InCycle (L.dirs i) (dirIndex (L.dirs i) • L.dirs j) ∧
      (dirIndex (L.dirs i) • L.dirs j = 0 → addOrderOf (L.dirs j) = dirIndex (L.dirs i)) := by
  obtain ⟨Q, grp, ft, ⟨π⟩⟩ := project (L.dirs i)
  let _ : AddCommGroup Q := grp
  let _ : Fintype Q := ft
  have rq : Rough (Fintype.card Q) (max k 4) := by
    rw [π.card]; exact rough.index _
  have ne : π.map (L.dirs j) ≠ 0 := fun h => out ((π.zero _).mp h)
  let P : LabelledOrdinaryCayley Q 1 :=
    { dirs := fun _ => π.map (L.dirs j)
      dirs_not_two_torsion := fun _ => rq.ordinary hk ne
      connected := π.connected L (fun _ : Fin 1 => j) (by
        intro a ha
        by_cases he : a = j
        · exact ⟨0, he.symm⟩
        · exact (ha ((π.zero _).mpr (inside a he))).elim) }
  have gen := generates_of_coincident P (π.map (L.dirs j)) (fun _ => Coincident.refl _)
  have order := ((generates_iff_card _).mp gen).trans π.card
  constructor
  · apply (π.zero _).mp
    rw [map_nsmul, ← order, addOrderOf_nsmul_eq_zero]
  · intro hz
    apply Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
    rw [← order]
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]

theorem stack_spans (L : LabelledOrdinaryCayley A k) {i j : Fin k}
    (inside : ∀ a, a ≠ j → InCycle (L.dirs i) (L.dirs a)) :
    PairSpans (L.dirs i) (L.dirs j) := by
  let H := cyclicSubgroup (L.dirs i)
  let K := cyclicSubgroup (L.dirs j)
  have mark (a : Fin k) : ∃ u ∈ H, ∃ v ∈ K, u + v = L.dirs a := by
    by_cases he : a = j
    · subst a
      exact ⟨0, H.zero_mem, _, InCycle.refl _, zero_add _⟩
    · exact ⟨_, inside a he, 0, K.zero_mem, add_zero _⟩
  intro z
  have r := L.connected 0 z
  have aux : ∃ u ∈ H, ∃ v ∈ K, u + v = z := by
    induction r with
    | refl => exact ⟨0, H.zero_mem, 0, K.zero_mem, zero_add _⟩
    | @tail x y _ h ih =>
      obtain ⟨a, ha⟩ := h
      obtain ⟨u, hu, v, hv, eq⟩ := ih
      obtain ⟨p, hp, q, hq, g⟩ := mark a
      rcases ha with he | he
      · exact ⟨_, H.add_mem hu hp, _, K.add_mem hv hq, by
          rw [add_add_add_comm, eq, g, he]⟩
      · refine ⟨_, H.sub_mem hu hp, _, K.sub_mem hv hq, ?_⟩
        calc
          u - p + (v - q) = u + v - (p + q) := by abel
          _ = y := by rw [eq, g, ← he, add_sub_cancel_right]
  obtain ⟨u, ⟨a, ha⟩, v, ⟨b, hb⟩, e⟩ := aux
  exact ⟨a, b, by rw [ha, hb, e]⟩

end Alspach8Reg
