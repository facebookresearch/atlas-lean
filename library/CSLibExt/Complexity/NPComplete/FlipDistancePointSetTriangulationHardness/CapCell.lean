/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Fan

/-!
# Separation along one cap chord

When opening a cap, move the starting position of its suffix from zero to one.
The same sign test for chords applies in both states, including the case where the
exterior endpoint is the right neighbor of the hub.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

/-- The last cap index, at the leftmost point. -/
def lastPos (n : ℕ) : Pos n := Fin.last (depth n + 1)

namespace Model

variable {n : ℕ} {t : Coeff n} {I : Instance} (M : Model t I) (u : Fin n)
  {d i j k : Pos n} {x y a c : Fin I.1}

/-- The numbered point at cap position `i`. -/
abbrev atCap (i : Pos n) := M.idx (tip u i)

/-- The set of numbered cap vertices from position `d` onward. -/
def pocket (d : Pos n) := suffix (M.atCap u) d.val

/-- The positive side of an increasing cap chord contains exactly the numbered vertices
at strictly intermediate positions of that cap. -/
theorem cap_positive (h : i < j) (x : Fin I.1) :
    0 < Orient (pts I) (M.atCap u i) (M.atCap u j) x ↔
      ∃ k, i < k ∧ k < j ∧ x = M.atCap u k := by
  constructor
  · intro hz
    obtain ⟨p,rfl⟩ := M.idx.surjective x
    rw [atCap,atCap,M.orient,Int.cast_pos] at hz
    by_cases hp : InCap u p
    · obtain ⟨k,rfl⟩ := hp
      obtain ⟨h₁,h₂⟩ := (cap_between t u h k).mp hz
      exact ⟨k,h₁,h₂,rfl⟩
    · exact (hz.not_ge (cap_outside t h hp).le).elim
  · rintro ⟨k,h₁,h₂,rfl⟩
    simp only [atCap, M.orient, Int.cast_pos, cap_between t u h k]
    exact ⟨h₁,h₂⟩

private theorem pocket_sign (gp : GeneralPosition (pts I)) (hi : d ≤ i) (h : i < j)
    (hx : x ∉ M.pocket u d) : Orient (pts I) (M.atCap u i) (M.atCap u j) x < 0 := by
  have ne (k : Pos n) (hk : d ≤ k) : M.atCap u k ≠ x := fun he => hx ⟨k,hk,he.symm⟩
  have nz := orient_ne_zero gp ((M.cap_arc gp u).1.ne h.ne) (ne j (hi.trans h.le)) (ne i hi)
  apply lt_of_le_of_ne _ nz
  apply le_of_not_gt
  intro hp
  obtain ⟨k,hk,_,he⟩ := (M.cap_positive u h x).mp hp
  exact ne k (hi.trans hk.le) he.symm

/-- With general position, an edge from a strictly intermediate vertex to a point
outside the suffix crosses its closing chord. -/
theorem pocket_escape (gp : GeneralPosition (pts I)) (h : d < k) (h' : k < lastPos n)
    (hx : x ∉ M.pocket u d) :
    Crosses (pts I) (M.atCap u k) x (M.atCap u d) (M.atCap u (lastPos n)) := by
  refine ⟨.inl ⟨(M.cap_positive u (h.trans h') _).mpr ⟨k,h,h',rfl⟩,
    M.pocket_sign u gp le_rfl (h.trans h') hx⟩,.inr ⟨?_,?_⟩⟩
  · rw [orient_cyclic]; exact M.pocket_sign u gp le_rfl h hx
  · rw [orient_cyclic, orient_swap_ab]; exact neg_pos.mpr (M.pocket_sign u gp h.le h' hx)

/-- With general position, any edge from outside the suffix that crosses one of its
internal chords crosses the closing chord. -/
theorem pocket_blocked (gp : GeneralPosition (pts I)) (hx : x ∉ M.pocket u d)
    (ha : a ∈ M.pocket u d) (hc : c ∈ M.pocket u d) (h : Crosses (pts I) x y a c) :
    Crosses (pts I) x y (M.atCap u d) (M.atCap u (lastPos n)) := by
  obtain ⟨i,hi,rfl⟩ := ha
  obtain ⟨j,hj,rfl⟩ := hc
  have hit {s t : Pos n} (hs : d ≤ s) (hst : s < t)
      (hc : Crosses (pts I) x y (M.atCap u s) (M.atCap u t)) :
      Crosses (pts I) x y (M.atCap u d) (M.atCap u (lastPos n)) := by
    have hn := M.pocket_sign u gp hs hst hx
    have hp := (hc.1.resolve_left fun h => hn.not_ge h.1.le).2
    obtain ⟨k,hk,hk',rfl⟩ := (M.cap_positive u hst y).mp hp
    exact (M.pocket_escape u gp (hs.trans_lt hk) (hk'.trans_le (Fin.le_last _)) hx).swap_left
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact hit hi lt h
  · exact (h.distinct.2.1 rfl).elim
  · exact hit hj gt h.swap_right

end Model

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
