module

public import Alspach8Reg.Flags

@[expose] public section

namespace Alspach8Reg.QuarticMarking

variable {A : Type} [AddCommGroup A] (M : QuarticMarking A)

structure Colouring where
  col : Fin 4 → A → Fin 2
  opposite : ∀ i x, col (M.rev i) (x + M.inc i) = col i x
  parallel : ∀ i j, i ≠ j → M.inc i = M.inc j → ∀ x, col i x ≠ col j x
  atMostTwo : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ∀ x,
    col i x = col j x → col j x ≠ col l x
  connected : ∀ c (p : A → Prop), (∀ i x, col i x = c → (p x ↔ p (x + M.inc i))) →
    ∀ x y, p x ↔ p y

variable [Fintype A] (number : A ≃ Fin (Fintype.card A))

theorem colouring (hn : 3 ≤ Fintype.card A)
    (h : HasEdgeIdKHamiltonDecomp (M.graph number) 2) : Nonempty M.Colouring := by
  obtain ⟨_,v,e,bij,part,walk⟩ := h
  let G := M.graph number
  let f : Fin 2 × Fin (Fintype.card A) ≃ M.Physical number := Equiv.ofBijective _ part
  let P (u : M.Physical number) := (f.symm u).1
  let C (i x) := P (M.flag number i x)
  have two : G.TwoAt P := G.two_at_of_tours hn v bij f walk
  have one : G.ConnectedColours P := G.connected_colours (by omega) v bij f walk
  have inc (i x) : G.incident (M.flag number i x) x :=
    (G.incidents (M.flag_uses number i x)).1
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro i x
    unfold C
    rw [M.flag_rev]
  · intro i j ne eq x he
    obtain ⟨a,b,_,_,_,_,distinct,all⟩ := two x (C j x)
    have g := (M.flag_inj number x).ne ne
    have useSame : G.Uses (G.ends (M.flag number i x)).1 (G.ends (M.flag number i x)).2
        (M.flag number j x) := by
      apply (SameUndirEdge.symm (M.flag_uses number i x)).trans
      rw [eq]
      exact M.flag_uses number j x
    rcases all _ he (inc i x) with h₁ | h₁ <;>
      rcases all _ rfl (inc j x) with h₂ | h₂
    · exact g (h₁.trans h₂.symm)
    · rw [h₁,h₂] at useSame
      exact distinct useSame
    · rw [h₁,h₂] at useSame
      exact distinct (SameUndirEdge.symm useSame)
    · exact g (h₁.trans h₂.symm)
  · intro i j l ij il jl x h₁ h₂
    exact two.no_three ((M.flag_inj number x).ne ij) ((M.flag_inj number x).ne il)
      ((M.flag_inj number x).ne jl) h₁ rfl h₂.symm (inc i x) (inc j x) (inc l x)
  · intro c p h
    apply one c p
    intro g hg
    apply h g.val.1 g.val.2
    unfold C
    rw [M.flag_self]
    exact hg

omit [Fintype A] in
theorem no_triple (D : M.Colouring) (i j l : Fin 4) (ij : i ≠ j) (il : i ≠ l)
    (jl : j ≠ l) (h : M.inc i = M.inc j) (g : M.inc i = M.inc l) : False := by
  have a := D.parallel i j ij h 0
  have b := D.parallel i l il g 0
  have c := D.parallel j l jl (h.symm.trans g) 0
  omega

omit [Fintype A] in
theorem other_pair (D : M.Colouring) (i j a b : Fin 4) (ij : i ≠ j)
    (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) (ab : a ≠ b)
    (h : M.inc i = M.inc j) (x : A) : D.col a x ≠ D.col b x := by
  intro eq
  have r := D.parallel i j ij h x
  have u := D.atMostTwo a b i ab ia.symm ib.symm x eq
  have v := D.atMostTwo a b j ab ja.symm jb.symm x eq
  omega

omit [Fintype A] in
/-- The two other labels must be the positive and negative rail. -/
theorem rail_reverse {e : Equiv.Perm (Fin 4)} {x b : A}
    (hx : x + x = 0) (hb : b + b ≠ 0)
    (h₀ : M.inc (e 0) = x) (h₁ : M.inc (e 1) = x)
    (h₂ : M.inc (e 2) = b) : M.rev (e 2) = e 3 := by
  have f₀ : M.rev (e 0) = e 0 := (M.fixed _).mpr (by rw [h₀,hx])
  have f₁ : M.rev (e 1) = e 1 := (M.fixed _).mpr (by rw [h₁,hx])
  obtain ⟨i,hi⟩ := e.surjective (M.rev (e 2))
  fin_cases i
  · exact ((by decide : (0 : Fin 4) ≠ 2) (e.injective (M.rev.injective (f₀.trans hi)))).elim
  · exact ((by decide : (1 : Fin 4) ≠ 2) (e.injective (M.rev.injective (f₁.trans hi)))).elim
  · exact (hb (by rw [← h₂]; exact (M.fixed _).mp hi.symm)).elim
  · exact hi.symm

omit [Fintype A] in
theorem rail_alternates (D : M.Colouring) {e : Equiv.Perm (Fin 4)} {x b : A}
    (hx : x + x = 0) (hb : b + b ≠ 0)
    (h₀ : M.inc (e 0) = x) (h₁ : M.inc (e 1) = x)
    (h₂ : M.inc (e 2) = b) (z : A) : D.col (e 2) (z + b) ≠ D.col (e 2) z := by
  have g := D.opposite (e 2) z
  rw [M.rail_reverse hx hb h₀ h₁ h₂,h₂] at g
  rw [← g]
  exact M.other_pair D _ _ _ _ (e.injective.ne (by decide : (0 : Fin 4) ≠ 1))
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (h₀.trans h₁.symm) _

omit [Fintype A] in
theorem rail_period (p : A → Fin 2) (b : A) (alt : ∀ z, p (z + b) ≠ p z)
    (n : ℕ) (z : A) : p (z + n • b) = p z ↔ n % 2 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := alt (z + n • b)
    rw [succ_nsmul, ← add_assoc]
    omega

end Alspach8Reg.QuarticMarking

namespace Alspach8Reg.QuarticMarking

variable {A : Type} [AddCommGroup A] [Fintype A] (M : QuarticMarking A)

/-- If the two alternating choices agree at antipodes, each coloured
component stays in a square. -/
theorem antipodal_square (D : M.Colouring) {e : Equiv.Perm (Fin 4)} {x b : A}
    (hx : x + x = 0) (hb : b + b ≠ 0)
    (h₀ : M.inc (e 0) = x) (h₁ : M.inc (e 1) = x)
    (h₂ : M.inc (e 2) = b) (h₃ : M.inc (e 3) = -b)
    (eq : D.col (e 2) x = D.col (e 2) 0) : Fintype.card A ≤ 4 := by
  classical
  let P (z : A) : Prop := z = 0 ∨ z = x ∨ z = b ∨ z = x + b
  let c := D.col (e 2) 0
  have alt := M.rail_alternates D hx hb h₀ h₁ h₂
  have nb : D.col (e 2) b ≠ c := by simpa [c] using alt 0
  have nxb : D.col (e 2) (x + b) ≠ c := by rw [show c = D.col (e 2) x from eq.symm]; exact alt x
  have lift (y) (hy : P y) : P (y + x) := by
    rcases hy with rfl | rfl | rfl | rfl
    · rw [zero_add]; exact .inr (.inl rfl)
    · rw [hx]; exact .inl rfl
    · rw [add_comm]; exact .inr (.inr (.inr rfl))
    · rw [add_right_comm,hx,zero_add]; exact .inr (.inr (.inl rfl))
  have fwd (i y) (he : D.col i y = c) (hy : P y) : P (y + M.inc i) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [h₀]; exact lift _ hy
    · rw [h₁]; exact lift _ hy
    · rw [h₂]
      rcases hy with rfl | rfl | rfl | rfl
      · rw [zero_add]; exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
      · exact (nb he).elim
      · exact (nxb he).elim
    · have diff := M.other_pair D _ _ _ _ (e.injective.ne (by decide : (0 : Fin 4) ≠ 1))
        (e.injective.ne (by decide : (0 : Fin 4) ≠ 2))
        (e.injective.ne (by decide : (0 : Fin 4) ≠ 3))
        (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
        (h₀.trans h₁.symm) y
      rw [h₃]
      rcases hy with rfl | rfl | rfl | rfl
      · exact (diff he.symm).elim
      · exact (diff (eq.trans he.symm)).elim
      · rw [add_neg_cancel]; exact .inl rfl
      · rw [add_neg_cancel_right]; exact .inr (.inl rfl)
  have covers (y : A) : P y := by
    refine (D.connected c P ?_ 0 y).mp (.inl rfl)
    intro i z h
    refine ⟨fwd i z h, fun hy => ?_⟩
    have g := fwd (M.rev i) (z + M.inc i) ((D.opposite i z).trans h) hy
    rwa [M.back_step] at g
  let f : Fin 4 → A := ![0,x,b,x+b]
  have surj : Function.Surjective f := by
    intro y
    rcases covers y with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  exact (Fintype.card_le_of_surjective f surj).trans_eq (Fintype.card_fin _)

theorem necessary (number : A ≃ Fin (Fintype.card A))
    (h : HasEdgeIdKHamiltonDecomp (M.graph number) 2) : ¬ M.Exceptional := by
  rintro (⟨x,b,e,h₀,h₁,h₂,h₃,hx,hb,bad⟩ | ⟨x,y,e,card,_,_,_,h₀,h₁,h₂,_⟩)
  · have low := ordinary_order hb
    have hn : 3 ≤ Fintype.card A := low.trans (Nat.le_of_dvd Fintype.card_pos
      (addOrderOf_dvd_card (x := b)))
    obtain ⟨D⟩ := M.colouring number hn h
    have alt := M.rail_alternates D hx hb h₀ h₁ h₂
    have period := rail_period (D.col (e 2)) b alt
    rcases bad with ⟨_,⟨n,odd⟩⟩ | ⟨m,hm,⟨n,even⟩,card,_,he⟩
    · have eq := (period (addOrderOf b) 0).mp (by rw [addOrderOf_nsmul_eq_zero, add_zero])
      omega
    · have eq := (period m 0).mpr (by omega)
      rw [zero_add, ← he] at eq
      have small := M.antipodal_square D hx hb h₀ h₁ h₂ h₃ eq
      omega
  · obtain ⟨D⟩ := M.colouring number (by omega) h
    exact M.no_triple D (e 0) (e 1) (e 2) (e.injective.ne (by decide))
      (e.injective.ne (by decide)) (e.injective.ne (by decide)) (h₀.trans h₁.symm)
      (h₀.trans h₂.symm)

end Alspach8Reg.QuarticMarking
