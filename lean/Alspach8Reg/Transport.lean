module

public import Alspach8Reg.SpecGate

@[expose] public section

namespace Alspach8Reg

variable {V W E F : Type*} {a b c d u v : V} {k n : ℕ}

theorem SameUndirEdge.refl (x y : V) : SameUndirEdge x y x y := .inl ⟨rfl, rfl⟩

theorem SameUndirEdge.symm (h : SameUndirEdge u v a b) : SameUndirEdge a b u v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

theorem SameUndirEdge.trans (h : SameUndirEdge u v a b) (g : SameUndirEdge a b c d) :
    SameUndirEdge u v c d := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact g
  · exact g.elim (fun e => .inr ⟨e.2, e.1⟩) (fun e => .inl ⟨e.2, e.1⟩)

theorem SameUndirEdge.map (f : V → W) (h : SameUndirEdge u v a b) :
    SameUndirEdge (f u) (f v) (f a) (f b) :=
  h.elim (fun e => .inl ⟨congrArg f e.1, congrArg f e.2⟩)
    (fun e => .inr ⟨congrArg f e.1, congrArg f e.2⟩)

theorem SameUndirEdge.pull {f : V → W} (hf : Function.Injective f)
    (h : SameUndirEdge (f u) (f v) (f a) (f b)) : SameUndirEdge u v a b :=
  h.elim (fun e => .inl ⟨hf e.1, hf e.2⟩) (fun e => .inr ⟨hf e.1, hf e.2⟩)

theorem cycNext_twice_ne (hn : 3 ≤ n) (i : Fin n) :
    cycNext (by omega) (cycNext (by omega) i) ≠ i := by
  intro h
  have hh : ((i.val + 1) % n + 1) % n = i.val := congrArg Fin.val h
  by_cases h1 : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hh
    by_cases h2 : i.val + 1 + 1 < n
    · rw [Nat.mod_eq_of_lt h2] at hh
      omega
    · rw [show i.val + 1 + 1 = n by omega, Nat.mod_self] at hh
      omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 0+1 < n)] at hh
    omega

theorem step_unique (hn : 3 ≤ n) {f : Fin n → V} (hf : Function.Injective f)
    {i j : Fin n} (h : SameUndirEdge (f i) (f (cycNext (by omega) i))
      (f j) (f (cycNext (by omega) j))) : i = j := by
  rcases h with ⟨h, _⟩ | ⟨h, g⟩
  · exact hf h
  · exact False.elim (cycNext_twice_ne hn i
      ((congrArg (cycNext (by omega)) (hf g)).trans (hf h).symm))

variable [Fintype V] [Fintype W]

theorem simple_of_tours {R : V → V → Prop} (card : n = Fintype.card V) (hn : 3 ≤ n)
    (t : Fin k → Fin n → V) (bij : ∀ j, Function.Bijective (t j))
    (adj : ∀ j i, R (t j i) (t j (cycNext (by omega) i)))
    (disj : ∀ j l, j ≠ l → ∀ x y, ¬ SameUndirEdge (t j x) (t j (cycNext (by omega) x))
      (t l y) (t l (cycNext (by omega) y)))
    (cover : ∀ x y, R x y → ∃ j i, SameUndirEdge x y (t j i) (t j (cycNext (by omega) i))) :
    HasSimpleKHamiltonDecomp R k := by
  subst n
  exact ⟨hn, t, fun j => ⟨hn, bij j, adj j⟩, disj, cover⟩

theorem HasSimpleKHamiltonDecomp.transport {R : V → V → Prop} {S : W → W → Prop}
    (h : HasSimpleKHamiltonDecomp R k) (f : V ≃ W) (hadj : ∀ x y, R x y ↔ S (f x) (f y)) :
    HasSimpleKHamiltonDecomp S k := by
  obtain ⟨hn, t, ham, disj, cov⟩ := h
  refine simple_of_tours (Fintype.card_congr f) hn (fun c i => f (t c i))
    (fun c => f.bijective.comp (ham c).bijective)
    (fun c i => (hadj _ _).mp ((ham c).step_adj i))
    (fun c d hcd i j he => disj c d hcd i j (SameUndirEdge.pull f.injective he)) ?_
  intro x y
  obtain ⟨x, rfl⟩ := f.surjective x
  obtain ⟨y, rfl⟩ := f.surjective y
  intro hxy
  obtain ⟨c, i, he⟩ := cov x y ((hadj _ _).mpr hxy)
  exact ⟨c, i, he.map f⟩

theorem labelled_of_tours {G : EdgeIdGraph V E} (card : n = Fintype.card V) (hn : 2 ≤ n)
    (t : Fin k → Fin n → V) (e : Fin k → Fin n → E)
    (bij : ∀ c, Function.Bijective (t c))
    (part : Function.Bijective (fun p : Fin k × Fin n => e p.1 p.2))
    (uses : ∀ c i, G.Uses (t c i) (t c (cycNext (by omega) i)) (e c i)) :
    HasEdgeIdKHamiltonDecomp G k := by
  subst n
  exact ⟨hn, t, e, bij, part, uses⟩

theorem HasEdgeIdKHamiltonDecomp.transport {G : EdgeIdGraph V E} {H : EdgeIdGraph W F}
    (h : HasEdgeIdKHamiltonDecomp G k) (f : V ≃ W) (g : E ≃ F)
    (he : ∀ e, H.Uses (f (G.ends e).1) (f (G.ends e).2) (g e)) :
    HasEdgeIdKHamiltonDecomp H k := by
  obtain ⟨hn, t, e, bij, part, walk⟩ := h
  refine labelled_of_tours (Fintype.card_congr f) hn (fun c i => f (t c i))
    (fun c i => g (e c i)) (fun c => f.bijective.comp (bij c)) (g.bijective.comp part) ?_
  intro c i
  exact (SameUndirEdge.map f (walk c i)).trans (he _)

theorem HasEdgeIdKHamiltonDecomp.toSimple {G : EdgeIdGraph V E} {R : V → V → Prop}
    (h : HasEdgeIdKHamiltonDecomp G k) (hn : 3 ≤ Fintype.card V) (hs : G.IsSimple)
    (ha : ∀ x y, R x y ↔ G.Adj x y) : HasSimpleKHamiltonDecomp R k := by
  obtain ⟨_, t, e, bij, part, walk⟩ := h
  refine ⟨hn, t, fun c => ⟨hn, bij c, fun i => (ha _ _).mpr ⟨e c i, walk c i⟩⟩, ?_, ?_⟩
  · intro c d hcd i j he
    have heq := hs (e c i) (e d j)
      ((SameUndirEdge.symm (walk c i)).trans (he.trans (walk d j)))
    have hp : (c, i) = (d, j) := part.1 heq
    exact hcd (congrArg Prod.fst hp)
  · intro x y hxy
    obtain ⟨z, hz⟩ := (ha _ _).mp hxy
    obtain ⟨⟨c, i⟩, rfl⟩ := part.2 z
    exact ⟨c, i, SameUndirEdge.trans hz (SameUndirEdge.symm (walk c i))⟩

theorem HasSimpleKHamiltonDecomp.toLabelled {R : V → V → Prop} {G : EdgeIdGraph V E}
    (h : HasSimpleKHamiltonDecomp R k) (hs : G.IsSimple)
    (ha : ∀ x y, R x y ↔ G.Adj x y) : HasEdgeIdKHamiltonDecomp G k := by
  obtain ⟨hn, t, ham, disj, cov⟩ := h
  choose e he using fun c i => (ha _ _).mp ((ham c).step_adj i)
  refine ⟨by omega, t, e, fun c => (ham c).bijective, ⟨?_, ?_⟩, he⟩
  · rintro ⟨c, i⟩ ⟨d, j⟩ (h : e c i = e d j)
    have hc := he c i
    rw [h] at hc
    have same := SameUndirEdge.trans hc (SameUndirEdge.symm (he d j))
    have hcd : c = d := Classical.byContradiction fun hne => disj c d hne i j same
    subst d
    exact Prod.ext rfl (step_unique hn (ham c).bijective.1 same)
  · intro z
    obtain ⟨c, i, hci⟩ := cov (G.ends z).1 (G.ends z).2
      ((ha _ _).mpr ⟨z, SameUndirEdge.refl _ _⟩)
    exact ⟨(c, i), (hs z (e c i) (hci.trans (he c i))).symm⟩

theorem edge_equiv {G : EdgeIdGraph V E} {H : EdgeIdGraph W F}
    (f : V ≃ W) (g : E ≃ F)
    (he : ∀ e, H.Uses (f (G.ends e).1) (f (G.ends e).2) (g e)) :
    HasEdgeIdKHamiltonDecomp G k ↔ HasEdgeIdKHamiltonDecomp H k := by
  refine ⟨fun h => h.transport f g he, ?_⟩
  intro h
  apply h.transport f.symm g.symm
  intro e
  obtain ⟨a, rfl⟩ := g.surjective e
  rw [Equiv.symm_apply_apply]
  have pair := SameUndirEdge.map f.symm (SameUndirEdge.symm (he a))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at pair
  exact pair

end Alspach8Reg
