module

public import Alspach8Reg.ReorderTours

@[expose] public section

namespace Alspach8Reg

variable {A Q : Type} [AddCommGroup A] [AddCommGroup Q] [Fintype Q] {x : A}
  {π : Projection x Q} {a b : ℕ}

theorem lanes_transitive (U : Fin a → Inner x) (R : Fin b → Ride π)
    (i : Fin a) (j : Fin b) : (lanes U R).Transitive := by
  intro u v
  obtain ⟨n,hn⟩ := (R j).reaches_column u v
  let z := (R j).go^[n] u
  have hz : π.map (v - z) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hn.symm
  obtain ⟨m,hm⟩ := (U i).generates.trans ((π.zero _).mp hz)
  have out (d : ℕ) : (lanes U R).reaches u ((R j).go^[d] u) := by
    induction d with
    | zero => exact .refl
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact .tail ih ⟨.inr j,rfl⟩
  have inside (d : ℕ) : (lanes U R).reaches z (z + d • (U i).dir) := by
    induction d with
    | zero => rw [zero_smul,add_zero]
    | succ d ih =>
      rw [succ_nsmul,← add_assoc]
      exact .tail ih ⟨.inl i,rfl⟩
  have h := inside m
  rw [hm,add_comm,sub_add_cancel] at h
  exact (out n).trans h

theorem one_commutes (U : Fin a → Inner x) (R : Fin 1 → Ride π) :
    (lanes U R).Commutes := by
  rintro (i | i) (j | j) z
  · exact add_right_comm z (U j).dir (U i).dir
  · exact ((R j).shift z _ (U i).inside).symm
  · exact (R i).shift z _ (U j).inside
  · rw [Subsingleton.elim i j]

theorem lanes_twice (U : Fin a → Inner x) (R : Fin b → Ride π) :
    ∀ i z, (lanes U R).go i ((lanes U R).go i z) ≠ z := by
  rintro (i | j) z
  · change z + (U i).dir + (U i).dir ≠ z
    rw [add_assoc]
    exact fun h => (U i).ordinary (add_left_cancel (h.trans (add_zero z).symm))
  · exact (R j).twice z

variable [Fintype A]

theorem one_order (U : Fin a → Inner x) (R : Fin 1 → Ride π) (ha : 0 < a)
    (ih : Moves.Solves A (a + 1)) : HasEdgeIdKHamiltonDecomp (lanes U R).graph (a + 1) :=
  (lanes U R).abelian (lanes_transitive U R ⟨0,ha⟩ 0) (one_commutes U R)
    0 (lanes_twice U R) (colourSplit a 1) ih

omit [Fintype A] in
/-- Moving to another generator of the same cyclic fibre does not change
the quotient, even if the generator labels were equal up to sign. -/
theorem Inner.width (u : Inner x) : addOrderOf u.dir = addOrderOf x := by
  have d (y z : A) (h : InCycle y z) : addOrderOf z ∣ addOrderOf y := by
    obtain ⟨n,rfl⟩ := h
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [smul_comm,addOrderOf_nsmul_eq_zero,smul_zero]
  exact Nat.dvd_antisymm (d _ _ u.inside) (d _ _ u.generates)

theorem Inner.coords (u : Inner x) (π : Projection x Q) (rep : Q → A)
    (hr : ∀ q, π.map (rep q) = q) :
    Function.Bijective (fun z : Q × Fin (addOrderOf u.dir) => rep z.1 + orbit u.dir z.2) := by
  apply bijective_of_surjection
  constructor
  · intro a
    have h : π.map (a - rep (π.map a)) = 0 := by rw [map_sub,hr,sub_self]
    obtain ⟨i,hi⟩ := (u.generates.trans ((π.zero _).mp h)).to_orbit
    exact ⟨(π.map a,i),by change rep _ + orbit _ i = a; rw [hi,add_comm,sub_add_cancel]⟩
  · rw [Fintype.card_prod,Fintype.card_fin,π.card,u.width,Nat.mul_comm,size_index]

theorem orbit_sum (x : A) (i j : Fin (addOrderOf x)) :
    orbit x (⟨(i.val + j.val) % addOrderOf x,Nat.mod_lt _ (addOrderOf_pos x)⟩) =
      orbit x i + orbit x j := by
  change ((i.val + j.val) % addOrderOf x) • x = i.val • x + j.val • x
  rw [← add_smul]
  generalize i.val + j.val = n
  conv => rhs; rw [← Nat.mod_add_div n (addOrderOf x)]
  rw [add_smul,Nat.mul_comm (addOrderOf x),mul_smul,addOrderOf_nsmul_eq_zero,smul_zero,add_zero]

end Alspach8Reg

namespace Alspach8Reg

variable {A Q : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Q] [Fintype Q]
  {x : A} {π : Projection x Q} {b : ℕ}

omit [AddCommGroup A] [Fintype A] in
theorem bundle_ids {w N : ℕ} (B : RotationBundle (b + 1) w N)
    (f : (Fin N × Fin w) ≃ A) :
    ∃ g : RotationBundle.Id (b + 1) w N ≃ (Fin 1 ⊕ Fin b) × A,
      (∀ z, g (.inl z) = (.inl 0,f z)) ∧
        ∀ c j h, g (.inr (c,j,h)) = (.inr c,f (B.order c j,h)) := by
  let g : RotationBundle.Id (b + 1) w N → (Fin 1 ⊕ Fin b) × A
    | .inl z => (.inl 0,f z)
    | .inr (c,j,h) => (.inr c,f (B.order c j,h))
  have bij : Function.Bijective g := by
    constructor
    · rintro (z | ⟨c,j,h⟩) (z' | ⟨d,l,u⟩) eq
      · exact congrArg Sum.inl (f.injective (congrArg Prod.snd eq))
      · have bad : (Sum.inl 0 : Fin 1 ⊕ Fin b) = .inr d := congrArg Prod.fst eq
        cases bad
      · have bad : (Sum.inr c : Fin 1 ⊕ Fin b) = .inl 0 := congrArg Prod.fst eq
        cases bad
      · have cd : c = d := Sum.inr.inj (congrArg Prod.fst eq)
        subst d
        have he : (B.order c j,h) = (B.order c l,u) := f.injective (congrArg Prod.snd eq)
        exact congrArg Sum.inr (Prod.ext rfl (Prod.ext
          ((B.order c).injective (Prod.mk.inj he).1) (Prod.mk.inj he).2))
    · rintro ⟨a | c,v⟩
      · rw [Subsingleton.elim a 0]
        exact ⟨.inl (f.symm v),Prod.ext rfl (f.apply_symm_apply _)⟩
      · obtain ⟨⟨j,h⟩,rfl⟩ := f.surjective v
        obtain ⟨i,rfl⟩ := (B.order c).surjective j
        exact ⟨.inr (c,i,h),rfl⟩
  exact ⟨Equiv.ofBijective g bij,fun _ => rfl,fun _ _ _ => rfl⟩

/-- In the chosen system of coset representatives the shift on one step
is the difference between its translated source and the next representative. -/
theorem bundle_coordinates (U : Fin 1 → Inner x) (R : Fin b → Ride π)
    (hn : 3 ≤ Fintype.card Q) (lift : HasRotationBundleDecomp (b + 1)
      (addOrderOf x) (Fintype.card Q)) :
    HasEdgeIdKHamiltonDecomp (lanes U R).graph (b + 1) := by
  let u := U 0
  have hw := ordinary_order u.ordinary
  rw [← u.width] at lift
  choose rep hr using π.onto
  let n := Fintype.equivFin Q
  let coord := Equiv.ofBijective _ (u.coords π rep hr)
  let f := (Equiv.prodCongr n.symm (Equiv.refl (Fin (addOrderOf u.dir)))).trans coord
  let order (c) := (R c).order.trans n
  have val (c j h) : f (order c j,h) = rep ((R c).order j) + orbit u.dir h := by
    change rep (n.symm (n ((R c).order j))) + orbit u.dir h = _
    rw [Equiv.symm_apply_apply]
  have time (c j h) : (R c).time (f (order c j,h)) = j := by
    have inH : InCycle x (orbit u.dir h) := u.inside.trans ⟨h.val,rfl⟩
    unfold Ride.time
    rw [val,map_add,hr,(π.zero _).mpr inH,add_zero,Equiv.symm_apply_apply]
  have voltage (c j) : ∃ a, orbit u.dir a =
      rep ((R c).order j) + (R c).jump j - rep ((R c).order (Grid.succH j)) := by
    apply InCycle.to_orbit
    apply u.generates.trans
    apply (π.zero _).mp
    rw [map_sub,map_add,hr,hr,(R c).follows,sub_self]
  choose shift hv using voltage
  let B : RotationBundle (b+1) (addOrderOf u.dir) (Fintype.card Q) :=
    ⟨hw,hn,order,shift⟩
  obtain ⟨g,vert,hor⟩ := bundle_ids B f
  apply (lift B).transport f g
  rintro (⟨j,h⟩ | ⟨c,j,h⟩)
  · rw [vert]
    refine .inl ⟨rfl,?_⟩
    change rep (n.symm j) + orbit u.dir (cycNext (by omega) h) =
      rep (n.symm j) + orbit u.dir h + u.dir
    rw [add_assoc,orbit_next]
  · rw [hor]
    refine .inl ⟨rfl,?_⟩
    change f (order c (Grid.succH j),⟨(h.val + (shift c j).val) % addOrderOf u.dir,
      Nat.mod_lt _ (addOrderOf_pos _)⟩) = (R c).go (f (order c j,h))
    unfold Ride.go
    rw [time,val,val,orbit_sum,hv]
    abel

end Alspach8Reg

namespace Alspach8Reg

variable {A Q : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Q] [Fintype Q]
  {x : A} {π : Projection x Q} {a b k : ℕ}

/-- Keep one inner label with all the remaining exterior tours, and give
one exterior tour to all the remaining inner labels. -/
def allocation (a b : ℕ) :
    ((Fin a ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin b)) ≃ (Fin (a+1) ⊕ Fin (b+1)) where
  toFun
    | .inl (.inl i) => .inl i.succ
    | .inl (.inr _) => .inr 0
    | .inr (.inl _) => .inl 0
    | .inr (.inr j) => .inr j.succ
  invFun
    | .inl i => Fin.cases (.inr (.inl 0)) (fun t => .inl (.inl t)) i
    | .inr j => Fin.cases (.inl (.inr 0)) (fun t => .inr (.inr t)) j
  left_inv := by
    rintro ((i | i) | (j | j))
    · rfl
    · fin_cases i; rfl
    · fin_cases j; rfl
    · rfl
  right_inv := by
    rintro (i | j)
    · cases i using Fin.cases <;> rfl
    · cases j using Fin.cases <;> rfl

theorem distribute_many (U : Fin (a+1) → Inner x) (R : Fin (b+1) → Ride π)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : 3 ≤ Fintype.card Q)
    (size : (a+1) + (b+1) = k)
    (ih : ∀ t, 0 < t → t < k → Moves.Solves A t)
    (lift : ∀ d : ℕ, 1 ≤ d → d ≤ k - 2 →
      HasRotationBundleDecomp (d+2) (addOrderOf x) (Fintype.card Q)) :
    HasEdgeIdKHamiltonDecomp (lanes U R).graph k := by
  let P := fun i : Fin a => U i.succ
  let H := fun _ : Fin 1 => U 0
  let T := fun _ : Fin 1 => R 0
  let S := fun j : Fin b => R j.succ
  have left := one_order P T ha (ih (a+1) (by omega) (by omega))
  have right : HasEdgeIdKHamiltonDecomp (lanes H S).graph (b+1) := by
    cases b with
    | zero => omega
    | succ b =>
      by_cases small : b = 0
      · subst b
        exact one_order H S (by decide) (ih 2 (by decide) (by omega))
      · exact bundle_coordinates H S hn (lift b (by omega) (by omega))
  have pair := Moves.join _ _ left right
  rw [size] at pair
  refine Moves.rename _ _ (allocation a b) ?_ pair
  rintro ((i | i) | (j | j)) v <;> rfl

theorem distribute_lanes (U : Fin a → Inner x) (R : Fin b → Ride π) (ha : 0 < a) (hb : 2 ≤ b)
    (hn : 3 ≤ Fintype.card Q) (size : a + b = k)
    (ih : ∀ t, 0 < t → t < k → Moves.Solves A t)
    (lift : ∀ d : ℕ, 1 ≤ d → d ≤ k - 2 →
      HasRotationBundleDecomp (d+2) (addOrderOf x) (Fintype.card Q)) :
    HasEdgeIdKHamiltonDecomp (lanes U R).graph k := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      by_cases single : a = 0
      · subst a
        rw [show k = b+2 by omega]
        exact bundle_coordinates U R hn (lift b (by omega) (by omega))
      · exact distribute_many U R (by omega) (by omega) hn size ih lift

theorem Exterior.distribute {L : LabelledOrdinaryCayley A k} {i : Fin k}
    {π : Projection (L.dirs i) Q} (E : Exterior L i π b)
    (hb : 2 ≤ b) (lt : b < k) (minimal : Minimum L i) (hn : 3 ≤ Fintype.card Q)
    (tours : HasLabelledKHamiltonDecomp Q b E.projected)
    (ih : ∀ t, 0 < t → t < k → Moves.Solves A t)
    (lift : ∀ d : ℕ, 1 ≤ d → d ≤ k - 2 →
      HasRotationBundleDecomp (d+2) (addOrderOf (L.dirs i)) (Fintype.card Q)) :
    HasLabelledKHamiltonDecomp A k L := by
  obtain ⟨a,U,R,size,transport⟩ := E.reorder minimal hn tours
  exact transport (distribute_lanes U R (by omega) hb hn size ih lift)

end Alspach8Reg
