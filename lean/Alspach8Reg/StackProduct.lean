module

public import Alspach8Reg.StackCoordinates
public import Alspach8Reg.Products

@[expose] public section

namespace Alspach8Reg

variable {A : Type} [AddCommGroup A] {k : ℕ}

theorem ordinary_symm (d : Fin k → A) (x y : A) (h : OrdinaryAdj d x y) :
    OrdinaryAdj d y x := by
  obtain ⟨i, g⟩ := h
  exact ⟨i, g.symm⟩

variable [Fintype A]

theorem simple_generators (L : LabelledOrdinaryCayley A k) (hk : 0 < k)
    (hd : DistinctDirections L.dirs) (gen : ∀ i, Generates (L.dirs i)) :
    HasSimpleKHamiltonDecomp (OrdinaryAdj L.dirs) k := by
  have b := natural_tours L hk gen
  have card := ordinary_order (L.dirs_not_two_torsion ⟨0, hk⟩)
  rw [(generates_iff_card _).mp (gen _)] at card
  exact HasEdgeIdKHamiltonDecomp.toSimple b card (labelled_simple L hd) (labelled_adj L)

theorem stack_product (st : Stong91Hypothesis) (L : LabelledOrdinaryCayley A k)
    (hk : 3 ≤ k) (distinct : DistinctDirections L.dirs) (i j : Fin k)
    (inside : ∀ a, a ≠ j → InCycle (L.dirs i) (L.dirs a)) (minimal : Minimum L i)
    (height : addOrderOf (L.dirs j) = dirIndex (L.dirs i))
    (bound : 6 * (k - 1) - 3 ≤ addOrderOf (L.dirs i)) :
    HasLabelledKHamiltonDecomp A k L := by
  classical
  let H := cyclicSubgroup (L.dirs i)
  let K := cyclicSubgroup (L.dirs j)
  let T := Finset.univ.erase j
  have tc : Fintype.card ↥T = k - 1 := by
    simp [T]
  let e := (Fintype.equivFinOfCardEq tc).symm
  let idx (a : Fin (k - 1)) := (e a).val
  have other (a) : idx a ≠ j := (Finset.mem_erase.mp (e a).property).1
  let d (a : Fin (k - 1)) : H := ⟨L.dirs (idx a), inside _ (other a)⟩
  let y : K := ⟨L.dirs j, InCycle.refl _⟩
  have gen (a) : Generates (d a) := full_in_subgroup _ (minimal _ (inside _ (other a)))
  have gy : Generates y := full_in_subgroup _ (InCycle.refl _)
  let P : LabelledOrdinaryCayley K 1 :=
    { dirs := fun _ => y
      dirs_not_two_torsion := fun _ h => L.dirs_not_two_torsion j (congrArg Subtype.val h)
      connected := connected_of_generator (d := fun _ : Fin 1 => y) 0 gy }
  let Q : LabelledOrdinaryCayley H (k - 1) :=
    { dirs := d
      dirs_not_two_torsion := fun a h => L.dirs_not_two_torsion (idx a) (congrArg Subtype.val h)
      connected := connected_of_generator (d := d) ⟨0, by omega⟩ (gen _) }
  have dp : DistinctDirections P.dirs := fun a b _ => Subsingleton.elim a b
  have dq : DistinctDirections Q.dirs := by
    intro a b he
    apply e.injective
    apply Subtype.ext
    apply distinct (idx a) (idx b)
    exact he.imp (congrArg Subtype.val) (congrArg Subtype.val)
  have cardH : Fintype.card H = addOrderOf (L.dirs i) := cycle_size _
  have cardK : Fintype.card K = dirIndex (L.dirs i) := (cycle_size _).trans height
  have prod := stong_simple st (simple_generators P (by decide) dp (fun _ => gy))
    (simple_generators Q (by omega) dq gen) (ordinary_symm _) (ordinary_symm _)
    (by decide) (by omega) (.inr (.inr (.inr (by rw [cardH]; simpa using bound))))
  rw [show 1 + (k - 1) = k by omega] at prod
  let f (p : K × H) := p.1.val + p.2.val
  have bij : Function.Bijective f := by
    apply bijective_of_surjection f
    constructor
    · intro z
      obtain ⟨a, b, he⟩ := stack_spans L inside z
      exact ⟨(⟨b • L.dirs j, b, rfl⟩, ⟨a • L.dirs i, a, rfl⟩), (add_comm _ _).trans he⟩
    · rw [Fintype.card_prod, cardH, cardK, Nat.mul_comm, size_index]
  have step (u v : K × H) :
      (CayleyAdj P.dirs u.1 v.1 ∧ u.2 = v.2) ∨
      (u.1 = v.1 ∧ CayleyAdj Q.dirs u.2 v.2) ↔ CayleyAdj L.dirs (f u) (f v) := by
    rcases u with ⟨x, a⟩
    rcases v with ⟨z, b⟩
    change (CayleyAdj P.dirs x z ∧ a = b) ∨ (x = z ∧ CayleyAdj Q.dirs a b) ↔
      CayleyAdj L.dirs (x.val + a.val) (z.val + b.val)
    constructor
    · rintro (⟨⟨l, rfl⟩, rfl⟩ | ⟨rfl, ⟨l, rfl⟩⟩)
      · exact ⟨j, add_right_comm _ _ _⟩
      · exact ⟨idx l, add_assoc _ _ _⟩
    · rintro ⟨l, hl⟩
      by_cases he : l = j
      · subst l
        have eq : f (x + y, a) = f (z, b) := (add_right_comm x.val (L.dirs j) a.val).trans hl
        have g := Prod.mk.inj (bij.1 eq)
        exact .inl ⟨⟨0, g.1⟩, g.2⟩
      · obtain ⟨t, ht⟩ := e.surjective ⟨l, Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩⟩
        have ht' : idx t = l := congrArg Subtype.val ht
        rw [← ht'] at hl
        have eq : f (x, a + d t) = f (z, b) :=
          (add_assoc x.val a.val (L.dirs (idx t))).symm.trans hl
        have g := Prod.mk.inj (bij.1 eq)
        exact .inr ⟨g.1, t, g.2⟩
  have adj (u v : K × H) : BoxAdj (OrdinaryAdj P.dirs) (OrdinaryAdj Q.dirs) u v ↔
      OrdinaryAdj L.dirs (f u) (f v) := by
    have split {B : Type} [AddCommGroup B] {m : ℕ} (g : Fin m → B) (x z : B) :
        OrdinaryAdj g x z ↔ CayleyAdj g x z ∨ CayleyAdj g z x := by
      unfold OrdinaryAdj CayleyAdj
      exact exists_or
    rw [split L.dirs, ← step, ← step]
    unfold BoxAdj
    rw [split P.dirs, split Q.dirs]
    grind
  exact (prod.transport (Equiv.ofBijective f bij) adj).toLabelled (labelled_simple L distinct)
    (labelled_adj L)

end Alspach8Reg
