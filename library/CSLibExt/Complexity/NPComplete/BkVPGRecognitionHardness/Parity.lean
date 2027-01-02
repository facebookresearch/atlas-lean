/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BkVPGRecognitionHardness.Sides

/-!
# Loops on a doubled grid

No point of a doubled path has two odd coordinates, so each step of a loop joins a point with even
coordinates to a midpoint, and the loop runs through a midpoint along its only two possible edges.
Hence a step of one such loop with both ends on another is a step of the other.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition
open StatMech.Lattice

/- A point with both coordinates odd. -/
def OddOdd (c : ℕ × ℕ) : Prop := c.1 % 2 = 1 ∧ c.2 % 2 = 1

private theorem nbr_of_odd1 {M X : ℕ × ℕ} (h1 : M.1 % 2 = 1) (h2 : M.2 % 2 = 0) (hX : GridAdj M X)
    (nX : ¬ OddOdd X) : X.2 = M.2 ∧ (X.1 + 1 = M.1 ∨ X.1 = M.1 + 1) := by
  obtain ⟨m1, m2⟩ := M; obtain ⟨x1, x2⟩ := X
  simp only [GridAdj, OddOdd] at *
  rcases hX with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> omega

private theorem nbr_of_odd2 {M X : ℕ × ℕ} (h1 : M.1 % 2 = 0) (h2 : M.2 % 2 = 1) (hX : GridAdj M X)
    (nX : ¬ OddOdd X) : X.1 = M.1 ∧ (X.2 + 1 = M.2 ∨ X.2 = M.2 + 1) := by
  obtain ⟨m1, m2⟩ := M; obtain ⟨x1, x2⟩ := X
  simp only [GridAdj, OddOdd] at *
  rcases hX with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ <;> omega

private theorem two_neighbours {M P Q d : ℕ × ℕ} (hM : (M.1 + M.2) % 2 = 1) (hP : GridAdj M P)
    (hQ : GridAdj M Q) (hd : GridAdj M d) (nP : ¬ OddOdd P) (nQ : ¬ OddOdd Q) (nd : ¬ OddOdd d)
    (hPQ : P ≠ Q) : d = P ∨ d = Q := by
  rcases (show (M.1 % 2 = 1 ∧ M.2 % 2 = 0) ∨ (M.1 % 2 = 0 ∧ M.2 % 2 = 1) by omega) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨p2, p1⟩ := nbr_of_odd1 h1 h2 hP nP
    obtain ⟨q2, q1⟩ := nbr_of_odd1 h1 h2 hQ nQ
    obtain ⟨d2, d1⟩ := nbr_of_odd1 h1 h2 hd nd
    have : P.1 ≠ Q.1 := fun e => hPQ (Prod.ext e (by omega))
    rcases (show d.1 = P.1 ∨ d.1 = Q.1 by omega) with e | e
    · left; exact Prod.ext e (by omega)
    · right; exact Prod.ext e (by omega)
  · obtain ⟨p1, p2⟩ := nbr_of_odd2 h1 h2 hP nP
    obtain ⟨q1, q2⟩ := nbr_of_odd2 h1 h2 hQ nQ
    obtain ⟨d1, d2⟩ := nbr_of_odd2 h1 h2 hd nd
    have : P.2 ≠ Q.2 := fun e => hPQ (Prod.ext (by omega) e)
    rcases (show d.2 = P.2 ∨ d.2 = Q.2 by omega) with e | e
    · left; exact Prod.ext (by omega) e
    · right; exact Prod.ext (by omega) e

/- In a simple loop without odd–odd points, a step joins each point with exactly one odd coordinate
to every neighbour of it on the loop. -/
private theorem step_at_mid {L : List (ℕ × ℕ)} (h : SimpleLoop L) (hL : ∀ c ∈ L, ¬ OddOdd c)
    {m d : ℕ × ℕ} (hm : m ∈ L) (hmid : (m.1 + m.2) % 2 = 1) (hd : d ∈ L) (hmd : GridAdj m d) :
    (m, d) ∈ csteps L ∨ (d, m) ∈ csteps L := by
  have hl : L ≠ [] := by intro h'; simp [h'] at hm
  have hn : 3 ≤ L.length := h.three
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  -- predecessor index
  obtain ⟨i', hi', hsucc⟩ : ∃ i', ∃ hi' : i' < L.length, (i' + 1) % L.length = i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨L.length - 1, by omega, by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]⟩
    · exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel hi0, Nat.mod_eq_of_lt hi]⟩
  have hj : (i + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
  have s1 : (L[i], L[(i + 1) % L.length]) ∈ csteps L := (mem_csteps_iff hl).mpr ⟨i, hi, rfl⟩
  have s2 : (L[i'], L[i]) ∈ csteps L := by
    rw [mem_csteps_iff hl]
    exact ⟨i', hi', by simp only [Prod.mk.injEq, true_and]; exact getElem_congr rfl hsucc.symm _⟩
  have a1 := h.adj _ s1
  have a2 := h.adj _ s2
  simp only at a1 a2
  have a2' : GridAdj L[i] L[i'] := by simp only [GridAdj] at a2 ⊢; omega
  have hne : L[(i + 1) % L.length] ≠ L[i'] := by
    intro e
    have := (List.Nodup.getElem_inj_iff h.nodup).mp e
    -- `(i + 1) % n = i'` and `(i' + 1) % n = i` force `n ≤ 2`
    rcases Nat.lt_or_ge (i + 1) L.length with c1 | c1
    · rw [Nat.mod_eq_of_lt c1] at this; subst this
      rcases Nat.lt_or_ge (i + 2) L.length with c2 | c2
      · rw [Nat.mod_eq_of_lt c2] at hsucc; omega
      · rw [show i + 1 + 1 = L.length by omega, Nat.mod_self] at hsucc; omega
    · rw [show i + 1 = L.length by omega, Nat.mod_self] at this; subst this
      rw [Nat.mod_eq_of_lt (by omega)] at hsucc; omega
  rcases two_neighbours hmid a1 a2' hmd (hL _ (List.getElem_mem hj)) (hL _ (List.getElem_mem hi'))
    (hL d hd) hne with e | e
  · left; rw [e]; exact s1
  · right; rw [e]; exact s2

/- **Face sides of two loops on a doubled grid.** For simple loops without odd–odd points, if every
point of `L'` off `L` is off the `ω` side of `L`, and one face on the `ω` side of `L` is off the
`ω'` side of `L'`, then no face is on both. -/
theorem side_disjoint_par {L L' : List (ℕ × ℕ)} (h : SimpleLoop L) (h' : SimpleLoop L')
    (hL : ∀ c ∈ L, ¬ OddOdd c) (hL' : ∀ c ∈ L', ¬ OddOdd c) {ω ω' : ℤ}
    (H1 : ∀ c ∈ L', c ∉ L → wind (csteps L) ((c.1 : ℤ), (c.2 : ℤ)) ≠ ω)
    {G : Site 2} (hG : wind (csteps L) (G 0, G 1) = ω) (hG' : wind (csteps L') (G 0, G 1) ≠ ω') :
    ∀ F : Site 2, wind (csteps L) (F 0, F 1) = ω → wind (csteps L') (F 0, F 1) ≠ ω' := by
  refine side_disjoint h h' (fun c d hcd h1 h2 => ?_) hG hG'
  have hc := (mem_csteps hcd).1
  have hd := (mem_csteps hcd).2
  have hadj := h'.adj _ hcd
  simp only at hadj
  by_cases hcL : c ∈ L
  · by_cases hdL : d ∈ L
    · exfalso
      have nc := hL' c hc
      have nd := hL' d hd
      rcases (show (c.1 + c.2) % 2 = 1 ∨ (d.1 + d.2) % 2 = 1 by
          obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d
          simp only [GridAdj, OddOdd] at hadj nc nd ⊢; omega) with hm | hm
      · rcases step_at_mid h hL hcL hm hdL hadj with e | e
        · exact h1 e
        · exact h2 e
      · have hadj' : GridAdj d c := by simp only [GridAdj] at hadj ⊢; omega
        rcases step_at_mid h hL hdL hm hcL hadj' with e | e
        · exact h2 e
        · exact h1 e
    · exact .inr ⟨hdL, H1 d hd hdL⟩
  · exact .inl ⟨hcL, H1 c hc hcL⟩

end MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.Internal
