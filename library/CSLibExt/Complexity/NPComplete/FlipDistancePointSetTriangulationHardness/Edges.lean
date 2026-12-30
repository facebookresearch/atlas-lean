/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Diameter

/-!
# Empty quadrilaterals along an arbitrary flip walk

The flip graph specifies only the change of the edge set. A crossing between an old edge
and a new edge identifies this change. The segment entering either incident face cannot
cross a surviving side, so it ends at the opposite vertex of that face.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open ConstrainedTriangulation (point)
open Internal.Geometry
open Cslib.Algorithms.Lean.Geometry (triangle_mem_iff_edge_signs)

/-- The instance type of the flip-distance problem. -/
abbrev Instance := FlipDistancePointSetTriangulationInstance

/-- A straight-line graph on the vertex indices of the instance. -/
abbrev Graph (I : Instance) := SimpleGraph (Fin I.1)

/-- The real coordinates of the indexed vertices of the instance. -/
noncomputable abbrev pts (I : Instance) := point (pointSet I)

variable {I : Instance} {G H : Graph I} {a b c d z : Fin I.1}

/-- The two endpoints of an edge of the flip graph are triangulations. -/
theorem triangulations (f : (flipGraph I).Adj G H) : IsTriangulation I G ∧ IsTriangulation I H := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp f |>.2 with h | h
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.2.1, h.1⟩

/-- Any two edges lost in one step of the flip graph coincide as unordered pairs. -/
theorem lost_unique (f : (flipGraph I).Adj G H) {e e' : Sym2 (Fin I.1)}
    (h : e ∈ G.edgeSet) (k : e ∉ H.edgeSet) (h' : e' ∈ G.edgeSet) (k' : e' ∉ H.edgeSet) :
    e = e' := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp f |>.2 with hf | hf
  · obtain ⟨r, _, s, _, he⟩ := hf.2.2
    have h₁ : e = r := by
      by_contra hn
      exact k (he.symm ▸ Set.mem_insert_of_mem _ (show e ∈ G.edgeSet \ {r} from ⟨h, hn⟩))
    have h₂ : e' = r := by
      by_contra hn
      exact k' (he.symm ▸ Set.mem_insert_of_mem _ (show e' ∈ G.edgeSet \ {r} from ⟨h', hn⟩))
    exact h₁.trans h₂.symm
  · obtain ⟨r, _, s, _, he⟩ := hf.2.2
    rw [he] at h h'
    exact (h.resolve_right (fun hr => k hr.1)).trans (h'.resolve_right (fun hr => k' hr.1)).symm

private theorem exit_side (gp : GeneralPosition (pts I))
    (tr : EmptyTri (pts I) G a b z) (cr : Crosses (pts I) a b c d)
    (hc : 0 < Orient (pts I) a b c) (hz : z ≠ c) :
    Crosses (pts I) b z c d ∨ Crosses (pts I) z a c d := by
  obtain ⟨_, _, hac, had, hbc, hbd⟩ := cr.distinct
  have hzd : z ≠ d := by
    rintro rfl
    rcases cr.2 with h | h
    · exact (not_lt_of_ge tr.1.le h.2)
    · exact (not_lt_of_ge hc.le h.1)
  let P := pts I
  let t := crossParam (P a) (P b) (P c) (P d)
  let u := crossParam (P c) (P d) (P a) (P b)
  let x := (1 - t) • P a + t • P b
  obtain ⟨ht, ht', hu, hu', he⟩ := crossParam_spec cr.1 cr.2
  have hx : x ∈ segment ℝ (P c) (P d) :=
    ⟨1 - u, u, sub_nonneg.mpr hu'.le, hu.le, by ring, he.symm⟩
  have hx' : t • P b + (0 : ℝ) • P z + (1 - t) • P a = x := by simp [x, add_comm]
  have hb := bary_unique tr.cyclic.1.ne' (by ring) hx'
  have hq : 0 < bary2 (P b) (P z) (P a) (P c) := div_pos hc tr.cyclic.1
  obtain ⟨y, hy, _, hy'⟩ := segment_exit_from_ac_edge tr.cyclic.1.ne'
    (hb.1 ▸ ht) hb.2.1.symm (hb.2.2 ▸ sub_pos.mpr ht') hq (tr.cyclic.2.2.2.2 c)
  have hyc := (convex_segment (P c) (P d)).segment_subset hx (left_mem_segment ℝ _ _) hy
  rcases hy' with h | h
  · exact .inl ((segment_inter_nonempty_iff_crosses gp hbc hbd hz hzd).mp ⟨y, h, hyc⟩)
  · exact .inr ((segment_inter_nonempty_iff_crosses gp hz hzd hac had).mp ⟨y, h, hyc⟩)

/-- In general position, if adjacent triangulations have crossing edges `ab` and `cd`,
and `c` is to the left of `ab`, then `abc` is an empty face in the first triangulation. -/
theorem exchange_face (gp : GeneralPosition (pts I)) (f : (flipGraph I).Adj G H)
    (hab : G.Adj a b) (hcd : H.Adj c d) (cr : Crosses (pts I) a b c d)
    (hc : 0 < Orient (pts I) a b c) : EmptyTri (pts I) G a b c := by
  obtain ⟨hG, hH⟩ := triangulations f
  have hn := ((isTriangulation_iff gp H).mp hH).1
  have hgone : s(a,b) ∉ H.edgeSet := fun h => hn _ _ _ _ h hcd cr
  obtain ⟨x, hx⟩ := exists_emptyTri_left gp hG hab ⟨c, hc⟩
  by_cases hxc : x = c
  · exact hxc ▸ hx
  have hkeep {u v : Fin I.1} (huv : G.Adj u v) (he : s(u,v) ≠ s(a,b)) :
      ¬ Crosses (pts I) u v c d := by
    apply hn _ _ _ _ _ hcd
    by_contra hv
    exact he (lost_unique f ((G.mem_edgeSet).mpr huv) hv ((G.mem_edgeSet).mpr hab) hgone)
  obtain ⟨h₁,h₂,h₃⟩ := hx.distinct
  rcases exit_side gp hx cr hc hxc with h | h
  · exact (hkeep hx.2.2.1 (by simp [h₁.symm, h₃.symm]) h).elim
  · exact (hkeep hx.2.2.2.1 (by simp [h₂.symm, h₃.symm]) h).elim

/-- No vertex is strictly to the left of all four boundary edges of the quadrilateral
of a flip in general position, with the new endpoints ordered on opposite sides of `ab`. -/
theorem no_interior (gp : GeneralPosition (pts I)) (f : (flipGraph I).Adj G H)
    (hab : G.Adj a b) (hcd : H.Adj c d) (cr : Crosses (pts I) a b c d)
    (hc : 0 < Orient (pts I) a b c) (hd : 0 < Orient (pts I) b a d)
    (hbc : 0 < Orient (pts I) b c z) (hca : 0 < Orient (pts I) c a z)
    (had : 0 < Orient (pts I) a d z) (hdb : 0 < Orient (pts I) d b z) : False := by
  have ha : a ≠ z := by rintro rfl; exact had.ne' (orient_self_right _ _ _)
  have hb : b ≠ z := by rintro rfl; exact hbc.ne' (orient_self_right _ _ _)
  rcases (orient_ne_zero gp hab.ne hb ha).lt_or_gt with h | h
  · have h' : 0 < Orient (pts I) b a z := by rw [orient_swap_ab]; exact neg_pos.mpr h
    exact (exchange_face gp f hab.symm hcd.symm cr.swap_left.swap_right hd).2.2.2.2 z
      ((triangle_mem_iff_edge_signs _ _ _ _ hd).2.mpr ⟨h', had, hdb⟩)
  · exact (exchange_face gp f hab hcd cr hc).2.2.2.2 z
      ((triangle_mem_iff_edge_signs _ _ _ _ hc).2.mpr ⟨h, hbc, hca⟩)

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
