/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Regions
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.PathConnected

/-!
# Segments entering a convex region

If a segment starts outside a closed region and avoids all its boundary edges, its
open segment stays outside. Working with the open segment permits the other endpoint
to be a vertex on the boundary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry Set

variable {n : ℕ} {P : Fin n → ℝ × ℝ} {S : Set (ℝ × ℝ)} {x y a b : Fin n}

/-- A closed convex region with a family of segments joining distinct numbered vertices
in the region and covering the frontier. -/
structure Fence (P : Fin n → ℝ × ℝ) (S : Set (ℝ × ℝ)) (R : Fin n → Fin n → Prop) : Prop where
  closed : IsClosed S
  convex : Convex ℝ S
  ends : ∀ a b, R a b → a ≠ b ∧ P a ∈ S ∧ P b ∈ S
  sides : ∀ z ∈ frontier S, ∃ a b, R a b ∧ z ∈ segment ℝ (P a) (P b)

namespace Fence

variable {R : Fin n → Fin n → Prop}

private theorem hit (gp : GeneralPosition P) (hxy : x ≠ y) (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) {z : ℝ × ℝ} (hz : z ∈ openSegment ℝ (P x) (P y))
    (hs : z ∈ segment ℝ (P a) (P b)) : Crosses P x y a b := by
  have hzy : z ≠ P y := by
    rintro rfl
    exact hxy (gp.1 (right_mem_openSegment_iff.mp hz))
  have hseg := openSegment_subset_segment ℝ _ _ hz
  have hs' : z ∈ segment ℝ (P y) (P x) := by rwa [segment_symm]
  by_cases ha : y = a
  · subst a
    exact (hzy (segment_inter_shared_endpoint gp hxy.symm hab hxb ⟨hs',hs⟩)).elim
  by_cases hb : y = b
  · subst b
    rw [segment_symm] at hs
    exact (hzy (segment_inter_shared_endpoint gp hxy.symm hab.symm hxa ⟨hs',hs⟩)).elim
  exact (segment_inter_nonempty_iff_crosses gp hxa hxb ha hb).mp ⟨z,hseg,hs⟩

/-- If `x` is outside a fenced region and `xy` crosses none of its sides, the open
segment stays outside. This follows by preconnectedness of the open segment and
`segment_inter_nonempty_iff_crosses` in general position. -/
theorem outside (F : Fence P S R) (gp : GeneralPosition P) (hx : P x ∉ S)
    (hn : ∀ a b, R a b → ¬ Crosses P x y a b) : openSegment ℝ (P x) (P y) ⊆ Sᶜ := by
  by_cases hxy : x = y
  · subst y; simpa using hx
  have hsub : openSegment ℝ (P x) (P y) ⊆ Sᶜ ∪ interior S := by
    intro z hz
    by_cases hs : z ∈ S
    · refine .inr (by_contra fun h => ?_)
      obtain ⟨a,b,he,hz'⟩ := F.sides z ⟨subset_closure hs,h⟩
      obtain ⟨hab,ha,hb⟩ := F.ends _ _ he
      exact hn _ _ he (hit gp hxy hab (fun e => hx (e ▸ ha)) (fun e => hx (e ▸ hb)) hz hz')
    · exact .inl hs
  have ho := F.closed.isOpen_compl
  have h₀ := mem_closure_iff.mp
    (segment_subset_closure_openSegment (left_mem_segment ℝ (P x) (P y))) Sᶜ ho hx
  have hp := (convex_openSegment (𝕜 := ℝ) (P x) (P y)).isPreconnected
  exact hp.subset_left_of_subset_union ho
    isOpen_interior (Set.disjoint_iff.mpr fun _ h => h.1 (interior_subset h.2)) hsub
    (Set.inter_comm _ _ ▸ h₀)

/-- In general position, if the first endpoint is outside the fenced region and the
segment crosses none of the fence segments, the far endpoint is not in the interior,
by `segment_subset_closure_openSegment`. -/
theorem endpoint (F : Fence P S R) (gp : GeneralPosition P) (hx : P x ∉ S)
    (hn : ∀ a b, R a b → ¬ Crosses P x y a b) : P y ∉ interior S := by
  have h := closure_mono (F.outside gp hx hn)
    (segment_subset_closure_openSegment (right_mem_segment ℝ (P x) (P y)))
  rw [closure_compl] at h
  exact h

/-- In general position a segment from outside crossing an internal chord must cross
some boundary segment, by convexity and `crossParam_spec`. -/
theorem blocks (F : Fence P S R) (gp : GeneralPosition P) (hx : P x ∉ S)
    (ha : P a ∈ S) (hb : P b ∈ S) (hc : Crosses P x y a b) :
    ∃ i j, R i j ∧ Crosses P x y i j := by
  by_contra! hn
  obtain ⟨hu,hu',hv,hv',he⟩ := crossParam_spec hc.1 hc.2
  exact F.outside gp hx hn ⟨_,_,sub_pos.mpr hu',hu,by ring,he⟩
    (F.convex ha hb (sub_pos.mpr hv').le hv.le (by ring))

end Fence

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
