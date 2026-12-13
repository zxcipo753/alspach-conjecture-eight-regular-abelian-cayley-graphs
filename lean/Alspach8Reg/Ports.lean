module

public import Alspach8Reg.MatchingPair
public import Alspach8Reg.Paint

@[expose] public section

namespace Alspach8Reg

/- The first coordinate of a port is a vertex. A permutation gives the
two incidences of each indexed edge without requiring an orientation. -/
namespace Ports

variable {V E : Type} {k : ℕ}

abbrev Frame (V : Type) := Equiv.Perm (V × Bool)

def Joined (a : Frame V) : Prop :=
  ∀ f : V → ℤ, (∀ x, f (a (x,false)).1 = f (a (x,true)).1) → ∀ x y, f x = f y

open MatchingPair

theorem orient_frame [Fintype V] (a : Frame V) (one : Joined a) (z : V) :
    ∃ q : V × Bool → Bool, (∀ x, q (x,true) = !q (x,false)) ∧
      ∀ x, q (a (x,true)) = !q (a (x,false)) := by
  let s (b : Bool) (p : V × Bool) := if b then a (flip (a.symm p)) else flip p
  have free (p : V × Bool) : flip p ≠ p := by
    rcases p with ⟨x,b⟩
    cases b <;> simp [MatchingPair.flip]
  have square (p : V × Bool) : flip (flip p) = p := by simp [MatchingPair.flip]
  have ne (b p) : s b p ≠ p := by
    cases b
    · exact free _
    · intro h
      apply free (a.symm p)
      exact a.injective (h.trans (a.apply_symm_apply _).symm)
  have back (b p) : s b (s b p) = p := by
    cases b
    · exact square _
    · change a (flip (a.symm (a (flip (a.symm p))))) = p
      rw [Equiv.symm_apply_apply,square,Equiv.apply_symm_apply]
  have connected (f : V × Bool → ℤ) (h : ∀ b p, f (s b p) = f p) (p q : V × Bool) :
      f p = f q := by
    let g (x : V) := f (x,false)
    have factor (t : V × Bool) : f t = g t.1 := by
      rcases t with ⟨x,b⟩
      cases b
      · rfl
      · exact h false (x,false)
    have along (x : V) : g (a (x,false)).1 = g (a (x,true)).1 := by
      have eq := h true (a (x,false))
      change f (a (flip (a.symm (a (x,false))))) = _ at eq
      rw [Equiv.symm_apply_apply] at eq
      rw [← factor,← factor]
      exact eq.symm
    exact (factor p).trans ((one g along p.1 q.1).trans (factor q).symm)
  obtain ⟨q,hq⟩ := orient s (z,false) ne back connected
  refine ⟨q,fun x => hq false (x,false),?_⟩
  intro x
  have h := hq true (a (x,false))
  change q (a (flip (a.symm (a (x,false))))) = _ at h
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- An independent frame for each colour suffices when the indexed edges
partition the physical edge IDs. Either stored endpoint order is allowed. -/
theorem colour [Fintype V] (G : EdgeIdGraph V E) (hn : 2 ≤ Fintype.card V)
    (idx : Fin k × V ≃ E) (a : Fin k → Frame V)
    (fit : ∀ c x, G.Uses (a c (x,false)).1 (a c (x,true)).1 (idx (c,x)))
    (one : ∀ c, Joined (a c)) :
    ∃ p : E → Ink k, (∀ c x, (p (idx (c,x))).1 = c) ∧
      (∀ x u, Hits G p x u) ∧ MonochromeConnected G p := by
  classical
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  choose q vertex edge using fun c => orient_frame (a c) (one c) z
  let p (e : E) : Ink k :=
    let t := idx.symm e
    (t.1,if (G.ends e).1 = (a t.1 (t.2,false)).1 then q t.1 (a t.1 (t.2,false))
      else q t.1 (a t.1 (t.2,true)))
  have col (c x) : (p (idx (c,x))).1 = c := by
    change (idx.symm (idx (c,x))).1 = c
    rw [Equiv.symm_apply_apply]
  have present (c x b) : Hits G p (a c (x,b)).1 (c,q c (a c (x,b))) := by
    let e := idx (c,x)
    have val : p e = (c,if (G.ends e).1 = (a c (x,false)).1 then
        q c (a c (x,false)) else q c (a c (x,true))) := by
      simp only [p,e,Equiv.symm_apply_apply]
    refine ⟨e,?_⟩
    have hl : (G.ends e).1 ≠ (G.ends e).2 := G.no_loops e
    have h : G.Uses (a c (x,false)).1 (a c (x,true)).1 e := fit c x
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [ite_eq_left h₁.symm] at val
      cases b
      · exact .inl ⟨h₁.symm,val⟩
      · exact .inr ⟨h₂.symm,by simp only [val,edge,reverseInk]⟩
    · rw [ite_eq_right (fun h => hl (h.trans h₁))] at val
      cases b
      · exact .inr ⟨h₁.symm,by simp only [val,edge,reverseInk,Bool.not_not]⟩
      · exact .inl ⟨h₂.symm,val⟩
  refine ⟨p,col,?_,?_⟩
  · rintro x ⟨c,b⟩
    have chooseSide : ∃ u, q c (x,u) = b := by
      by_cases h : q c (x,false) = b
      · exact ⟨false,h⟩
      · exact ⟨true,by rw [vertex]; cases g : q c (x,false) <;> cases b <;> grind⟩
    obtain ⟨u,hu⟩ := chooseSide
    obtain ⟨⟨y,v⟩,eq⟩ := (a c).surjective (x,u)
    have he := present c y v
    rw [eq,hu] at he
    exact he
  · intro c f hf x y
    let g (u : V) : ℤ := if f u then 1 else 0
    have along (u : V) : g (a c (u,false)).1 = g (a c (u,true)).1 := by
      have eq := hf _ (col c u)
      rcases fit c u with ⟨h,j⟩ | ⟨h,j⟩ <;> unfold g <;> rw [h,j,eq]
    have eq := one c g along x y
    unfold g at eq
    by_cases h : f x = true <;> by_cases l : f y = true <;> simp_all

theorem tours [Fintype V] [Fintype E] (G : EdgeIdGraph V E) (hn : 2 ≤ Fintype.card V)
    (idx : Fin k × V ≃ E) (a : Fin k → Frame V)
    (fit : ∀ c x, G.Uses (a c (x,false)).1 (a c (x,true)).1 (idx (c,x)))
    (one : ∀ c, Joined (a c)) : HasEdgeIdKHamiltonDecomp G k := by
  obtain ⟨p,_,hits,connected⟩ := colour G hn idx a fit one
  exact paint_tours G p hn (Fintype.card_congr idx.symm) hits connected

end Ports

end Alspach8Reg
