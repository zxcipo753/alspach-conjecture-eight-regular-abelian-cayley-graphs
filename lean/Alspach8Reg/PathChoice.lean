module

public import Alspach8Reg.Bounds

@[expose] public section

namespace Alspach8Reg.Paths

variable {X I : Type} [AddCommGroup X] [DecidableEq X] [DecidableEq I]

def path (z a : X) : Finset X := {z,z+a,z+a+a}

def block (z a : X) (n : ℕ) : Finset X :=
  (Finset.range (n+1)).image fun i => z + i • a

def forbidden (a : X) (B : Finset X) : Finset X :=
  B ∪ B.image (fun x => x - a) ∪ B.image (fun x => x - a - a)

theorem forbidden_size (a : X) (B : Finset X) : (forbidden a B).card ≤ 3 * B.card := by
  have := Finset.card_union_le B (B.image (fun x => x - a))
  have := Finset.card_union_le (B ∪ B.image (fun x => x - a)) (B.image (fun x => x - a - a))
  have h₁ : (B.image (fun x => x - a)).card ≤ B.card := Finset.card_image_le
  have h₂ : (B.image (fun x => x - a - a)).card ≤ B.card := Finset.card_image_le
  unfold forbidden
  omega

theorem clears {a z : X} {B : Finset X} (h : z ∉ forbidden a B) :
    Disjoint (path z a) B := by
  rw [Finset.disjoint_left]
  intro x hx hg
  apply h
  simp only [path,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨_,hg,add_sub_cancel_right _ _⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨_,hg,by rw [add_sub_cancel_right,add_sub_cancel_right]⟩)

theorem block_size (z a : X) (n : ℕ) : (block z a n).card ≤ n + 1 :=
  Finset.card_image_le.trans_eq (Finset.card_range _)

theorem path_block (z a : X) : path z a = block z a 2 := by
  ext x
  simp only [path,block,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,by decide,by simp⟩
    · exact ⟨1,by decide,by simp⟩
    · exact ⟨2,by decide,by rw [two_nsmul,add_assoc]⟩
  · rintro ⟨i,hi,rfl⟩
    interval_cases i <;> simp [two_nsmul,add_assoc]

theorem path_size (z a : X) : (path z a).card ≤ 3 := by
  rw [path_block]
  exact block_size _ _ _

theorem path_distinct {a : X} (ordinary : a + a ≠ 0) (z : X) :
    (path z a).card = 3 := by
  have na := ordinary_ne_zero ordinary
  have l : z ≠ z + a := fun h => na (add_left_cancel (h.symm.trans (add_zero z).symm))
  have r : z + a ≠ z + a + a := fun h =>
    na (add_left_cancel (h.symm.trans (add_zero _).symm))
  have both : z ≠ z + a + a := by
    rw [add_assoc]
    exact fun h => ordinary (add_left_cancel (h.symm.trans (add_zero _).symm))
  unfold path
  rw [Finset.card_insert_of_notMem (show z ∉ ({z+a,z+a+a} : Finset X) by simp [l,both]),
    Finset.card_insert_of_notMem (show z+a ∉ ({z+a+a} : Finset X) by simp [r]),Finset.card_singleton]

/-- For the repeated step there are only two extra starts before the block. -/
theorem same_step (z a : X) (n : ℕ) :
    (forbidden a (block z a n)).card ≤ n + 3 := by
  apply le_trans _ (block_size (z-a-a) a (n+2))
  apply Finset.card_le_card
  intro v hv
  simp only [forbidden,block,Finset.mem_union,Finset.mem_image,Finset.mem_range] at hv ⊢
  rcases hv with (⟨i,hi,rfl⟩ | ⟨y,⟨i,hi,rfl⟩,rfl⟩) | ⟨y,⟨i,hi,rfl⟩,rfl⟩
  · exact ⟨i+2,by omega,by rw [add_smul,two_nsmul]; abel⟩
  · exact ⟨i+1,by omega,by rw [succ_nsmul]; abel⟩
  · exact ⟨i,by omega,by abel⟩

def Placed (a : I → X) (damage : I → Finset X) (B : Finset X) (T : Finset I)
    (f : I → X) : Prop :=
  (∀ i ∈ T, f i ∉ damage i ∧ Disjoint (path (f i) (a i)) B) ∧
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (path (f i) (a i)) (path (f j) (a j))

variable [Fintype X]

theorem free {a : X} {B U D : Finset X}
    (room : (forbidden a B).card + 3 * U.card + D.card < Fintype.card X) :
    ∃ z : X, z ∉ D ∧ Disjoint (path z a) B ∧ Disjoint (path z a) U := by
  have h := forbidden_size a U
  have := Finset.card_union_le (forbidden a B) (forbidden a U)
  have := Finset.card_union_le (forbidden a B ∪ forbidden a U) D
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (forbidden a B ∪ forbidden a U ∪ D).card < (Finset.univ : Finset X).card by
      rw [Finset.card_univ]; omega)
  simp only [Finset.mem_union,not_or] at hz
  exact ⟨z,hz.2,clears hz.1.1,clears hz.1.2⟩

theorem extend {a : I → X} {damage : I → Finset X} {B : Finset X} {T : Finset I}
    {f : I → X} (placed : Placed a damage B T f) (j : I) (fresh : j ∉ T)
    (room : (forbidden (a j) B).card + 9 * T.card + (damage j).card < Fintype.card X) :
    ∃ g, Placed a damage B (insert j T) g := by
  let U := T.biUnion (fun i => path (f i) (a i))
  have size : U.card ≤ 3 * T.card := by
    calc
      _ ≤ ∑ i ∈ T, (path (f i) (a i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ T, 3 := Finset.sum_le_sum (fun _ _ => path_size _ _)
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨z,ok,away,sep⟩ := free (a := a j) (B := B) (U := U) (D := damage j) (by omega)
  have dis (i) (hi : i ∈ T) : Disjoint (path z (a j)) (path (f i) (a i)) :=
    sep.mono_right fun _ h => Finset.mem_biUnion.mpr ⟨i,hi,h⟩
  let g (i) := if i = j then z else f i
  have old (i) (hi : i ∈ T) : g i = f i := ite_eq_right (fun h : i = j => fresh (h ▸ hi))
  have new : g j = z := ite_eq_left rfl
  refine ⟨g,?_,?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with he | h
    · rw [he,new]; exact ⟨ok,away⟩
    · rw [old i h]; exact placed.1 i h
  · intro i hi l hl ne
    rcases Finset.mem_insert.mp hi with he | h <;> rcases Finset.mem_insert.mp hl with e | g'
    · exact (ne (he.trans e.symm)).elim
    · rw [he,new,old l g']; exact dis l g'
    · rw [e,new,old i h]; exact (dis i h).symm
    · rw [old i h,old l g']; exact placed.2 i h l g' ne

theorem pack (a : I → X) (damage : I → Finset X) (B : Finset X) (T : Finset I)
    (room : ∀ i ∈ T, (forbidden (a i) B).card + 9 * (T.card - 1) + (damage i).card <
      Fintype.card X) : ∃ f, Placed a damage B T f := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp [Placed]⟩
  | @insert j T fresh ih =>
    have card := Finset.card_insert_of_notMem fresh
    obtain ⟨f,hf⟩ := ih (by
      intro i hi
      have := room i (Finset.mem_insert_of_mem hi)
      omega)
    exact extend hf j fresh (by have := room j (Finset.mem_insert_self _ _); omega)

end Alspach8Reg.Paths
