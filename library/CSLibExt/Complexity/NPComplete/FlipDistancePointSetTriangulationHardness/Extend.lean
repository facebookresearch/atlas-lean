/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Filling

/-!
# Recovering a core triangulation from a full triangulation

Restrict to the retained points and extend maximally. With the same walls and tiling,
the enlarged core cannot change the full triangulation. In particular, one core will
work with several different choices of the lens bits.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

variable {n : ℕ} {t : Coeff n} {I : Instance} {M : Model t I} {w : Option (Fin n)}

/-- Extend a noncrossing graph to a triangulation in general position, using
`Set.Finite.exists_maximal` on the noncrossing supergraphs. -/
theorem extend_graph (gp : GeneralPosition (pts I)) (A : Graph I) (ha : Planar (pts I) A) :
    ∃ G, IsTriangulation I G ∧ A ≤ G := by
  classical
  let S := {T : Graph I | A ≤ T ∧ ConstrainedTriangulation.SegmentsMeetAtEndpoints (pointSet I) T}
  have h : A ∈ S := ⟨le_rfl,(segmentsMeetAtEndpoints_iff_not_crosses gp A).mpr ha⟩
  obtain ⟨G,hg⟩ := (Set.toFinite S).exists_maximal ⟨A,h⟩
  refine ⟨G,⟨hg.1.2,?_⟩,hg.1.1⟩
  intro H hh hle
  exact hg.2 ⟨hg.1.1.trans hle,hh⟩ hle

namespace Core

variable (C : Core M w) {T : Graph I}

/-- In general position restrict a full triangulation containing the walls to the retained
vertices, then extend there to a triangulation still containing the rim. -/
theorem extend (gp : GeneralPosition (pts I)) (hg : IsTriangulation I T) (hr : M.walls w ≤ T) :
    ∃ G, IsTriangulation C.small G ∧ C.rim ≤ G ∧ T.comap C.embed ≤ G := by
  have hp : Planar (pts C.small) (T.comap C.embed) := by
    intro a b c d hab hcd hc
    apply ((isTriangulation_iff gp T).mp hg).1 (C.embed a) (C.embed b)
      (C.embed c) (C.embed d) hab hcd
    simpa only [Crosses, Orient, C.coords] using hc
  obtain ⟨G,hG,h⟩ := extend_graph (C.gp gp) _ hp
  exact ⟨G,hG,(SimpleGraph.comap_monotone C.embed hr).trans h,h⟩

private theorem kept (ht : Clean t) (hg : IsTriangulation I T) (hr : M.walls w ≤ T)
    {x y : Fin I.1} (he : T.Adj x y) (hn : ¬ ∃ r, x ∈ M.region w r ∧ y ∈ M.region w r) :
    x ∈ Set.range C.embed := by
  by_contra hx
  obtain ⟨r,hm,h⟩ := C.enclosed ht x hx
  obtain ⟨a,b,hab,hc⟩ := h y (fun hy => hn ⟨r,hm,hy⟩)
  rw [C.map_rim] at hab
  exact ((isTriangulation_iff (M.gp ht C.three_full) T).mp hg).1 _ _ _ _ he (hr hab) hc

/-- Suppose a full triangulation contains the given local pieces and agrees off the
regions with a subgraph of a triangulated core containing the rim. Then it is exactly
the expansion of that core, assuming the configuration is clean. -/
theorem recover (ht : Clean t) {q : Fin n → Pos n} {b : Slot n → Bool}
    (hg : IsTriangulation I T) (hi : M.inside w q b ≤ T)
    {G : Graph C.small} (hc : IsTriangulation C.small G) (hr : C.rim ≤ G)
    (hout : ∀ x y, T.Adj (C.embed x) (C.embed y) →
      (¬ ∃ r, C.embed x ∈ M.region w r ∧ C.embed y ∈ M.region w r) → G.Adj x y) :
    T = M.draw w q b (G.map C.embed) := by
  have hw := (M.keep_walls w q b).trans hi
  apply hg.eq_of_le (C.triangulation ht q b hc hr).prop
  intro x y he
  by_cases hn : ∃ r, x ∈ M.region w r ∧ y ∈ M.region w r
  · left
    by_contra h
    obtain ⟨a,c,hac,hcr⟩ := (C.filling ht q b hc hr).complete x y ⟨he.ne,hn⟩ h
    exact ((isTriangulation_iff (M.gp ht C.three_full) T).mp hg).1 _ _ _ _ he (hi hac) hcr
  · obtain ⟨a,rfl⟩ := C.kept ht hg hw he hn
    obtain ⟨c,rfl⟩ := C.kept ht hg hw he.symm (by rintro ⟨r,h₁,h₂⟩; exact hn ⟨r,h₂,h₁⟩)
    exact .inr ⟨SimpleGraph.map_adj_apply.mpr (hout a c he hn),hn⟩

end Core

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
