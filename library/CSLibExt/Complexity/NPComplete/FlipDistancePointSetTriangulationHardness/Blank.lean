/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Rotation

/-!
# A flip with no prescribed orientation

Use an unoriented condition on three vertices so that the same flip argument applies
to either row of a lens and either direction along the row.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry
open Cslib.Algorithms.Lean.Geometry (Straddles triangle_mem_iff_edge_signs)

/-- No point of `P` lies strictly inside the triangle. -/
def Blank {N : ℕ} (P : Fin N → ℝ × ℝ) (a b c : Fin N) :=
  ∀ x, P x ∉ interior (convexHull ℝ {P a, P b, P c})

variable {N : ℕ} {P : Fin N → ℝ × ℝ} {a b c : Fin N}

/-- Exchange the first two vertices without changing the interior. -/
theorem Blank.swap (h : Blank P a b c) : Blank P b a c := by
  unfold Blank at *
  rwa [Set.insert_comm]

/-- Exchange the last two vertices without changing the interior. -/
theorem Blank.last (h : Blank P a b c) : Blank P a c b := by
  unfold Blank at *
  rwa [Set.pair_comm (P c) (P b)]

/-- If the orientations of `ab` and `ac` at each numbered point never have opposite
strict signs and `abc` is nondegenerate, no numbered point lies in its interior. This
uses `triangle_mem_iff_edge_signs` in the positive orientation. -/
theorem blank_of_sides (hz : Orient P a b c ≠ 0)
    (h : ∀ x, ¬ Straddles (Orient P a b x) (Orient P a c x)) : Blank P a b c := by
  have pos {i j : Fin N} (ho : 0 < Orient P a i j)
      (hs : ∀ x, ¬ Straddles (Orient P a i x) (Orient P a j x)) : Blank P a i j := by
    intro x hx
    obtain ⟨hi,_,hj⟩ := (triangle_mem_iff_edge_signs _ _ _ _ ho).2.mp hx
    change 0 < Orient P j a x at hj
    rw [orient_swap_ab] at hj
    exact hs x (.inl ⟨hi,neg_pos.mp hj⟩)
  rcases lt_or_gt_of_ne hz with h' | h'
  · apply Blank.last
    apply pos (by rw [orient_swap_bc]; exact neg_pos.mpr h')
    intro x hx
    exact h x (hx.elim (fun h => .inr h.symm) (fun h => .inl h.symm))
  · exact pos h' h

/-- Flip the diagonal `ab` to `cd` in the union of two empty triangles, in either
orientation. The graph is triangulated and in general position, all five old edges are
present and the diagonals cross. The returned graph contains the new empty triangle
at `a`, by `flip_adj_flipGraph`, `flip_emptyTri_new` and `flipEdge_edgeSet`. -/
theorem pivot {I : Instance} {G : Graph I} {a b c d : Fin I.1}
    (gp : GeneralPosition (pts I)) (hg : IsTriangulation I G)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (had : G.Adj a d) (hbd : G.Adj b d)
    (hc : Blank (pts I) a b c) (hd : Blank (pts I) a b d) (cr : Crosses (pts I) a b c d) :
    ∃ H, (flipGraph I).Adj G H ∧ Blank (pts I) a c d ∧
      H.edgeSet = insert s(c,d) (G.edgeSet \ {s(a,b)}) := by
  rcases cr.2 with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have t₁ : EmptyTri (pts I) G a b c := ⟨h₁,hab,hbc,hac.symm,hc⟩
    have t₂ : EmptyTri (pts I) G b a d :=
      ⟨by rw [orient_swap_ab]; exact neg_pos.mpr h₂,hab.symm,had,hbd.symm,hd.swap⟩
    have tr := (flip_emptyTri_new gp t₁ t₂ cr).2.cyclic.cyclic
    exact ⟨_,flip_adj_flipGraph gp hg t₁ t₂ cr,Blank.last tr.2.2.2.2,
      flipEdge_edgeSet _ cr.distinct.2.1⟩
  · have t₁ : EmptyTri (pts I) G a b d := ⟨h₂,hab,hbd,had.symm,hd⟩
    have t₂ : EmptyTri (pts I) G b a c :=
      ⟨by rw [orient_swap_ab]; exact neg_pos.mpr h₁,hab.symm,hac,hbc.symm,hc.swap⟩
    have tr := (flip_emptyTri_new gp t₁ t₂ cr.swap_right).2.cyclic.cyclic
    refine ⟨_,flip_adj_flipGraph gp hg t₁ t₂ cr.swap_right,tr.2.2.2.2,?_⟩
    rw [flipEdge_edgeSet _ cr.distinct.2.1.symm,Sym2.eq_swap (a := d) (b := c)]

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
