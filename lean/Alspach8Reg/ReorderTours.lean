module

public import Alspach8Reg.TourOrders

@[expose] public section

namespace Alspach8Reg

variable {A Q : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Q] [Fintype Q]
  {k b : ℕ} {L : LabelledOrdinaryCayley A k} {i : Fin k} {π : Projection (L.dirs i) Q}
  (E : Exterior L i π b)

namespace Exterior

omit [Fintype A] [Fintype Q] in
theorem exterior_nonzero (j : Fin b) : π.map (L.dirs (E.label j)) ≠ 0 := by
  rw [← E.value]
  exact ordinary_ne_zero (E.projected.dirs_not_two_torsion j)

omit [Fintype A] [Fintype Q] in
include E in
theorem inner_list (minimal : Minimum L i) :
    ∃ (a : ℕ) (U : Fin a → Inner (L.dirs i)) (idx : Fin a → Fin k),
      a + b = k ∧ Function.Injective idx ∧ ∀ j, (U j).dir = L.dirs (idx j) := by
  classical
  let T := Finset.univ.filter (fun j => π.map (L.dirs j) = 0)
  have eq : Finset.univ.image E.label = Finset.univ \ T := by
    ext j
    simp only [T,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_sdiff,Finset.mem_filter]
    constructor
    · rintro ⟨a,rfl⟩
      exact E.exterior_nonzero _
    · exact E.covers j
  have size := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ E.injective,Finset.card_univ,
    Finset.card_sdiff_of_subset (Finset.subset_univ T),Finset.card_univ,
    Fintype.card_fin,Fintype.card_fin] at size
  have le := Finset.card_le_univ T
  rw [Fintype.card_fin] at le
  let f := (Fintype.equivFinOfCardEq (by simp : Fintype.card ↥T = T.card)).symm
  let idx (j) := (f j).val
  have inside (j) : InCycle (L.dirs i) (L.dirs (idx j)) :=
    (π.zero _).mp (Finset.mem_filter.mp (f j).property).2
  let U (j) : Inner (L.dirs i) :=
    ⟨L.dirs (idx j),L.dirs_not_two_torsion _,inside j,minimal _ (inside j)⟩
  exact ⟨T.card,U,idx,by omega,fun _ _ h => f.injective (Subtype.ext h),fun _ => rfl⟩

omit [Fintype A] [Fintype Q] in
/-- One lifted step, with a separate physical tail for the negative orientation. -/
theorem signed_jump {q t y : Q} (d : A)
    (edge : SameUndirEdge q t y (y + π.map d)) :
    ∃ a s : A, q + π.map a = t ∧ q + π.map s = y ∧
      ∀ z : A, SameUndirEdge z (z + a) (z + s) (z + s + d) := by
  rcases edge with ⟨u,v⟩ | ⟨u,v⟩
  · exact ⟨d,0,by rw [u,v],by rw [map_zero,add_zero,u],fun z => by
      rw [add_zero]; exact .refl _ _⟩
  · refine ⟨-d,-d,?_,?_,?_⟩
    · rw [map_neg,u,add_neg_cancel_right,v]
    · rw [map_neg,u,add_neg_cancel_right]
    · intro z; exact .inr ⟨(neg_add_cancel_right _ _).symm,rfl⟩

theorem reorder (minimal : Minimum L i) (hn : 3 ≤ Fintype.card Q)
    (tours : HasLabelledKHamiltonDecomp Q b E.projected) :
    ∃ (a : ℕ) (U : Fin a → Inner (L.dirs i)) (R : Fin b → Ride π), a + b = k ∧
      (HasEdgeIdKHamiltonDecomp (lanes U R).graph k → HasLabelledKHamiltonDecomp A k L) := by
  obtain ⟨a,U,idx,size,inj,val⟩ := E.inner_list minimal
  obtain ⟨_,v,e,bij,part,walk⟩ := tours
  let d (c j) := L.dirs (E.label (e c j).1)
  have signed (c j) : ∃ a s : A,
      v c j + π.map a = v c (Grid.succH j) ∧ v c j + π.map s = (e c j).2 ∧
      ∀ z : A, SameUndirEdge z (z + a) (z + s) (z + s + d c j) := by
    apply signed_jump (π := π) (d c j)
    have h := walk c j
    change SameUndirEdge (v c j) (v c (Grid.succH j)) (e c j).2
      ((e c j).2 + E.projected.dirs (e c j).1) at h
    rw [E.value] at h
    exact h
  choose jump offset trace tail pair using signed
  let R (c : Fin b) : Ride π :=
    ⟨hn,Equiv.ofBijective _ (bij c),jump c,trace c⟩
  let out (c : Fin b) (z : A) := (E.label (e c ((R c).time z)).1,z + offset c ((R c).time z))
  let send (p : (Fin a ⊕ Fin b) × A) : Fin k × A :=
    Sum.elim (fun j => (idx j,p.2)) (fun c => out c p.2) p.1
  have link (c z) :
      ((out c z).1,π.map (out c z).2) =
      (E.label (e c ((R c).time z)).1,(e c ((R c).time z)).2) := by
    have eq : v c ((R c).time z) = π.map z := (R c).order.apply_symm_apply _
    exact Prod.ext rfl (by
      change π.map (z + offset c ((R c).time z)) = _
      rw [map_add,← tail,eq])
  have ne (j c z) : idx j ≠ (out c z).1 := by
    intro he
    apply E.exterior_nonzero (e c ((R c).time z)).1
    change π.map (L.dirs (out c z).1) = 0
    rw [← he,← val]
    exact (π.zero _).mpr (U j).inside
  have mapInj : Function.Injective send := by
    rintro ⟨j | c,z⟩ ⟨l | d,y⟩ he
    · change (idx j,z) = (idx l,y) at he
      exact Prod.ext (congrArg Sum.inl (inj (Prod.mk.inj he).1)) (Prod.mk.inj he).2
    · exact (ne j d y (congrArg Prod.fst he)).elim
    · exact (ne l c z (congrArg Prod.fst he.symm)).elim
    · change out c z = out d y at he
      have eq := link c z
      rw [he,link] at eq
      obtain ⟨h,g⟩ := Prod.mk.inj eq
      have ht : (d,(R d).time y) = (c,(R c).time z) := part.1 (Prod.ext (E.injective h) g)
      obtain ⟨dc,ts⟩ := Prod.mk.inj ht
      subst d
      have last : z + offset c ((R c).time z) = y + offset c ((R c).time y) :=
        congrArg Prod.snd he
      rw [ts] at last
      exact Prod.ext rfl (add_right_cancel last)
  have gb := bijective_of_injection send ⟨mapInj,by simp [size]⟩
  refine ⟨a,U,R,size,?_⟩
  intro dec
  unfold HasLabelledKHamiltonDecomp
  apply dec.transport (Equiv.refl _) (Equiv.ofBijective _ gb)
  rintro ⟨j | c,z⟩
  · exact .inl ⟨rfl,congrArg (z + ·) (val j)⟩
  · exact pair c ((R c).time z) z

end Exterior

end Alspach8Reg
