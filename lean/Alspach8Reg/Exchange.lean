module

public import Alspach8Reg.BinarySets

@[expose] public section

namespace Alspach8Reg.Binary

variable {A : Type} [AddCommGroup A] [DecidableEq A] [Fintype A]

theorem swap_spans (n : Fintype.card A = 16) {T : Finset A} (size : T.card = 4)
    (nz : 0 ∉ T) {H : AddSubgroup A} (_hp : Proper H) (hi : In T H)
    {a b : A} (ha : Removable T a) (hb : b ∉ H) : Spans (insert b (T.erase a)) := by
  intro K hk x
  have h₁ : In (T.erase a) K := fun z hz => hk _ (Finset.mem_insert_of_mem hz)
  have h₂ : In T K := by
    intro z hz
    by_cases h : z = a
    · rw [h]
      exact ha K h₁
    · exact h₁ z (Finset.mem_erase.mpr ⟨h, hz⟩)
  by_contra hx
  have hm : In (insert 0 T) K := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact K.zero_mem
    · exact h₂ y hy
  have hn : In (insert 0 T) H := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact H.zero_mem
    · exact hi y hy
  exact hb (shared n ⟨x, hx⟩ ⟨insert 0 T, by rw [Finset.card_insert_of_notMem nz, size],
    hm, hn⟩ (hk b (Finset.mem_insert_self _ _)))

theorem second_exchange (n : Fintype.card A = 16) {B : Finset A}
    (hB : Spans B) (nz : 0 ∉ B) (inv : ∀ x ∈ B, x + x = 0)
    {b c x y t : A} (ht : t ∉ B) (nt : t ≠ 0) (hx : x ∈ B) (hy : y ∈ B)
    (hxy : x ≠ y) (hxb : x ≠ b) (hyb : y ≠ b) (hxc : x ≠ c) (hyc : y ≠ c)
    (hbc : b ≠ c) (hne : t ≠ x + y) :
    Spans (insert t (B.erase b)) ∨ Spans (insert t (B.erase c)) := by
  by_contra! bad
  obtain ⟨H, h₁, hp⟩ := obstruction bad.1
  obtain ⟨K, h₂, properK⟩ := obstruction bad.2
  have nx : x ≠ 0 := fun h => nz (h ▸ hx)
  have ny : y ≠ 0 := fun h => nz (h ▸ hy)
  have xn : x ≠ t := fun h => ht (h ▸ hx)
  have yn : y ≠ t := fun h => ht (h ▸ hy)
  have d : x + y ≠ 0 := fun h => hxy (add_right_cancel (h.trans (inv y hy).symm))
  have u : x ≠ x + y := fun h => ny (add_left_cancel (h.symm.trans (add_zero _).symm))
  have v : y ≠ x + y := fun h => nx (add_right_cancel (h.symm.trans (zero_add _).symm))
  have ax := h₁ x (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxb, hx⟩))
  have ay := h₁ y (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyb, hy⟩))
  have bx := h₂ x (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxc, hx⟩))
  have by' := h₂ y (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyc, hy⟩))
  have both := five ⟨nx, ny, nt, d⟩ ⟨hxy, xn, u, yn, v, hne⟩
    ⟨bx, by', h₂ t (Finset.mem_insert_self _ _), K.add_mem bx by'⟩
    ⟨ax, ay, h₁ t (Finset.mem_insert_self _ _), H.add_mem ax ay⟩
  have inc : In B H := by
    intro z hz
    by_cases h : z = b
    · subst z
      exact shared n properK both (h₂ b
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbc, hz⟩)))
    · exact h₁ z (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, hz⟩))
  obtain ⟨z, hz⟩ := hp
  exact hz (hB H inc z)

def Split (S : Finset A) : Prop :=
  ∃ T B : Finset A, T.card = 4 ∧ B.card = 4 ∧ T ∪ B = S ∧ Spans T ∧ Spans B

def Punctured (S : Finset A) : Prop :=
  ∃ (H : AddSubgroup A) (a : A), a ∈ S ∧ a ∉ H ∧ In (S.erase a) H

omit [AddCommGroup A] [Fintype A] in
theorem exchange_partition {T B : Finset A} {a b : A} (ha : a ∈ T) (hb : b ∈ B)
    (hd : Disjoint T B) (hc : T.card = 4) (hd' : B.card = 4) :
    (insert b (T.erase a)).card = 4 ∧ (insert a (B.erase b)).card = 4 ∧
    insert b (T.erase a) ∪ insert a (B.erase b) = T ∪ B := by
  have nb : b ∉ T := fun h => Finset.disjoint_left.mp hd h hb
  have na : a ∉ B := Finset.disjoint_left.mp hd ha
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => nb (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem ha, hc]
  · rw [Finset.card_insert_of_notMem (fun h => na (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem hb, hd']
  · ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    by_cases h : z = a
    · subst z; simp [ha]
    by_cases g : z = b
    · subst z; simp [hb]
    simp [h, g]

theorem split_or_punctured (n : Fintype.card A = 16) {S : Finset A}
    (size : S.card = 8) (nz : 0 ∉ S) (inv : ∀ x ∈ S, x + x = 0) (span : Spans S) :
    Split S ∨ Punctured S := by
  classical
  have partition : ∃ T B : Finset A, T.card = 4 ∧ B.card = 4 ∧ T ∪ B = S ∧ Spans B := by
    obtain ⟨T, hT, tc⟩ := Finset.exists_subset_card_eq (s := S) (by omega : 4 ≤ S.card)
    let B := S \ T
    have bc : B.card = 4 := by
      dsimp [B]; rw [Finset.card_sdiff_of_subset hT, size, tc]
    have un : T ∪ B = S := by
      ext z
      simp only [B, Finset.mem_union, Finset.mem_sdiff]
      exact ⟨fun h => h.elim (fun a => hT a) And.left, fun h => or_iff_not_imp_left.mpr
        fun a => ⟨h, a⟩⟩
    by_cases h : Spans T
    · exact ⟨B, T, bc, tc, (Finset.union_comm _ _).trans un, h⟩
    obtain ⟨H, hi, hp⟩ := obstruction h
    have ⟨x, hx⟩ := hp
    have outside : ∃ b ∈ S, b ∉ H := by
      by_contra! inc
      exact hx (span H inc x)
    obtain ⟨b, hb, ho⟩ := outside
    have hb' : b ∈ B := Finset.mem_sdiff.mpr ⟨hb, fun h => ho (hi _ h)⟩
    have nt : 0 ∉ T := fun h => nz (hT h)
    obtain ⟨a, ha, _, _, _, ra, _⟩ :=
      movable_pair n hp hi nt (fun z hz => inv z (hT hz)) tc
    have disj : Disjoint T B :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁
    obtain ⟨c₁, c₂, eq⟩ := exchange_partition ha hb' disj tc bc
    exact ⟨_, _, c₂, c₁, (Finset.union_comm _ _).trans (eq.trans un),
      swap_spans n tc nt hp hi ra ho⟩
  obtain ⟨T, B, tc, bc, rfl, hB⟩ := partition
  have hd : Disjoint T B := by
    apply Finset.card_union_eq_card_add_card.mp
    omega
  have nt : 0 ∉ T := fun h => nz (Finset.mem_union_left _ h)
  have nb : 0 ∉ B := fun h => nz (Finset.mem_union_right _ h)
  by_cases hs : Spans T
  · exact .inl ⟨T, B, tc, bc, rfl, hs, hB⟩
  obtain ⟨H, hi, hp⟩ := obstruction hs
  have ⟨x, hx⟩ := hp
  have ho : ∃ b ∈ B, b ∉ H := by
    by_contra! inc
    exact hx (hB H inc x)
  obtain ⟨b, hb, hbo⟩ := ho
  by_cases h : ∃ c ∈ B, b ≠ c ∧ c ∉ H
  · obtain ⟨c, hc, hbc, hco⟩ := h
    have ha : 2 ≤ ((B.erase b).erase c).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, hc⟩),
        Finset.card_erase_of_mem hb, bc]
    obtain ⟨u, hu, v, hv, huv⟩ := pair_in ha
    simp only [Finset.mem_erase] at hu hv
    obtain ⟨p, hp', q, hq, hpq, rp, rq⟩ :=
      movable_pair n hp hi nt (fun z hz => inv z (Finset.mem_union_left _ hz)) tc
    have good : ∃ t ∈ T, Removable T t ∧ t ≠ u + v := by
      by_cases g : p = u + v
      · exact ⟨q, hq, rq, fun hq' => hpq (g.trans hq'.symm)⟩
      · exact ⟨p, hp', rp, g⟩
    obtain ⟨t, ht, rt, he⟩ := good
    have step (a : A) (ha : a ∈ B) (out : a ∉ H) (ok : Spans (insert t (B.erase a))) :
        Split (T ∪ B) := by
      obtain ⟨c₁, c₂, eq⟩ := exchange_partition ht ha hd tc bc
      exact ⟨_, _, c₁, c₂, eq, swap_spans n tc nt hp hi rt out, ok⟩
    rcases second_exchange n hB nb (fun z hz => inv z (Finset.mem_union_right _ hz))
        (Finset.disjoint_left.mp hd ht) (fun g => nt (g ▸ ht)) hu.2.2 hv.2.2 huv hu.2.1
        hv.2.1 hu.1 hv.1 hbc he with h₁ | h₂
    · exact .inl (step b hb hbo h₁)
    · exact .inl (step c hc hco h₂)
  · refine .inr ⟨H, b, Finset.mem_union_right _ hb, hbo, ?_⟩
    intro y hy
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    rcases Finset.mem_union.mp hy with h₁ | h₂
    · exact hi y h₁
    · exact Classical.byContradiction fun ho => h ⟨y, h₂, hne.symm, ho⟩

end Alspach8Reg.Binary
