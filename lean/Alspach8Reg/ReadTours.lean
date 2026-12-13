module

public import Alspach8Reg.BandCheck
public import Alspach8Reg.TourIncidence

@[expose] public section

namespace Alspach8Reg

theorem read_tours {V E : Type} {k n : ℕ} (G : EdgeIdGraph V E) (hn : 0 < n)
    (v : Fin k → Fin n → V) (e : Fin k × Fin n ≃ E)
    (bij : ∀ c, Function.Bijective (v c))
    (walk : ∀ c i, G.Uses (v c i) (v c (cycNext hn i)) (e (c,i))) :
    ∃ p : E → Ink k, (∀ g, (p g).1 = (e.symm g).1) ∧
      (∀ x u, Hits G p x u) ∧ MonochromeConnected G p := by
  have sign (c i) : ∃ b : Bool, if b then
      v c i = (G.ends (e (c,i))).2 ∧ v c (cycNext hn i) = (G.ends (e (c,i))).1
    else v c i = (G.ends (e (c,i))).1 ∧ v c (cycNext hn i) = (G.ends (e (c,i))).2 := by
    rcases walk c i with a | a
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩
  choose b hb using sign
  let p (g : E) := ((e.symm g).1,b (e.symm g).1 (e.symm g).2)
  have hp (c i) : p (e (c,i)) = (c,b c i) := by unfold p; rw [Equiv.symm_apply_apply]
  refine ⟨p,fun _ => rfl,?_,?_⟩
  · rintro x ⟨c,u⟩
    obtain ⟨i,rfl⟩ := (bij c).2 x
    cases u
    · refine ⟨e (c,i),?_⟩
      rw [hp]
      have h := hb c i
      split at h
      · rename_i ht
        exact .inr ⟨h.1.symm,by simp [reverseInk,ht]⟩
      · rename_i ht
        exact .inl ⟨h.1.symm,Prod.ext rfl (Bool.eq_false_iff.mpr ht)⟩
    · let j := Grid.back i
      have h := hb c j
      rw [show cycNext hn j = i from Grid.next_back i] at h
      refine ⟨e (c,j),?_⟩
      rw [hp]
      split at h
      · rename_i ht
        exact .inl ⟨h.2.symm,Prod.ext rfl ht⟩
      · rename_i ht
        exact .inr ⟨h.2.symm,by simp [reverseInk,Bool.eq_false_iff.mpr ht]⟩
  · intro c f h x y
    have con := G.connected_colours hn v bij e walk
    apply (con c (fun z => f z = f y) ?_ x y).mpr rfl
    intro g hg
    rw [h g hg]

namespace Grid

variable {m w : ℕ} {φ : Fin w → Fin w}

def turnEquiv (φ : Equiv.Perm (Fin w)) (j : Fin m) : Equiv.Perm (Fin w) :=
  if j.val + 1 < m then Equiv.refl _ else φ

theorem turn_apply (φ : Equiv.Perm (Fin w)) (j : Fin m) (h : Fin w) :
    turnEquiv φ j h = turn (m := m) φ j.val h := by
  unfold turnEquiv turn
  split <;> rfl

theorem hits_weld (hm : 2 ≤ m) (hw : 3 ≤ w) (φ : Equiv.Perm (Fin w))
    (P : ℕ → Row w) (all : ∀ x u, Hits (graph hm hw φ) (paint P) x u) :
    Weld m φ P := by
  intro j hj h u
  let i : Fin m := ⟨j,hj⟩
  let a := succH i
  let y := turn (m := m) φ j h
  change Fits (P a.val) y (P j 2 h) u
  obtain ⟨⟨l,d,x⟩,⟨he,g⟩ | ⟨he,g⟩⟩ := all (a,y) u
  · change (d,x) = (a,y) at he
    obtain ⟨hd,hx⟩ := Prod.mk.inj he
    subst d
    subst x
    fin_cases l
    · exact .inl g
    · exact .inr (.inl g)
    · exact .inr (.inr (.inl g))
  · change advance hm hw φ l (d,x) = (a,y) at he
    right; right; right
    by_cases hl : l = 2
    · subst l
      change (succH d,turn (m := m) φ d.val x) = (succH i,turn (m := m) φ i.val h) at he
      have hd : d = i := (circle m).injective (Prod.mk.inj he).1
      subst d
      have eq : x = h := (turnEquiv φ i).injective (by
        rw [turn_apply,turn_apply]
        exact (Prod.mk.inj he).2)
      subst x
      exact .inr (.inr g)
    · unfold advance at he
      rw [ite_eq_right hl] at he
      have hd : d = a := (Prod.mk.inj he).1
      have hx : x = back y := (circle w).injective
        ((show succH x = y from (Prod.mk.inj he).2).trans (next_back y).symm)
      subst d
      subst x
      rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
      · exact .inl g
      · exact .inr (.inl g)

def Decorated (hm : 2 ≤ m) (hw : 3 ≤ w) (φ : Fin w → Fin w) (i : Fin m) : Prop :=
  ∃ p : Fin 3 × Cell m w → Ink 3, (∀ x u, Hits (graph hm hw φ) p x u) ∧
    MonochromeConnected (graph hm hw φ) p ∧ ∀ c, ∃ x, (p (2,i,x)).1 = c

theorem seam_grow (hm : 2 ≤ m) (hw : 3 ≤ w) (φ : Equiv.Perm (Fin w))
    (g : Decorated hm hw φ ⟨m - 1,by omega⟩) (n : ℕ) :
    HasEdgeIdKHamiltonDecomp (graph (by omega : 2 ≤ m + 2 * n) hw φ) 3 := by
  obtain ⟨p,hits,one,mixed⟩ := g
  let P (j : ℕ) : Row w := fun a h => p (a,⟨j % m,Nat.mod_lt _ (by omega)⟩,h)
  have eq : paint (m := m) P = p := by
    funext e
    rcases e with ⟨a,j,h⟩
    change p (a,⟨j.val % m,_⟩,h) = p (a,j,h)
    rw [show (⟨j.val % m,Nat.mod_lt _ (by omega)⟩ : Fin m) = j from
      Fin.ext (Nat.mod_eq_of_lt j.isLt)]
  have weld := hits_weld hm hw φ P (by rw [eq]; exact hits)
  have close : Closed m φ P := (trace_iff hm hw).mpr (by rw [eq]; exact one)
  let B := fun x => p (2,⟨m-1,by omega⟩,x)
  obtain ⟨U,V,band⟩ := band_exists B mixed
  refine every_period hm hw φ.surjective weld close band ?_ n
  funext h
  have last : (⟨(m-1) % m,Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m-1,by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  unfold P B
  rw [last]

end Grid

end Alspach8Reg
