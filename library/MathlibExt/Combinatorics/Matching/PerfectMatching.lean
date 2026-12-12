/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:
openai/math, lean/ComparatorChallenges/TriangleFace.lean (3344da59991ed94f9ba711217b29c1d760badfa6).
No copyright holder is stated in the source file.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in lean/formalization.yaml).
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.EndpointMapMultigraph

/-!
# The labelled perfect-matching polytope

Degree-one edge selections and their convex hull in edge-label coordinates. Parallel edges
remain distinct coordinates, and endpoint incidences count a loop twice.

## References

* OpenAI, [*Entropy and Face Dimension of the Perfect-Matching Polytope*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf), 2026, §1.
* OpenAI, [TriangleFace.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TriangleFace.lean).
-/

public section

namespace EndpointMapMultigraph

variable {V E : Type*}

/-- A labelled edge set is a perfect matching if each vertex has degree one in it. Endpoint
incidences are counted with multiplicity, so a loop cannot be selected. -/
def IsLabelledPerfectMatching (end₁ end₂ : E → V) (M : Finset E) : Prop :=
  ∀ u, degreeWithin end₁ end₂ M u = 1

/-- A labelled perfect matching has degree one at each vertex, with endpoint multiplicity. -/
theorem isLabelledPerfectMatching_iff {end₁ end₂ : E → V} {M : Finset E} :
    IsLabelledPerfectMatching end₁ end₂ M ↔ ∀ u, degreeWithin end₁ end₂ M u = 1 := by
  rw [IsLabelledPerfectMatching]

/-- In a loopless selected edge set, a perfect matching has exactly one edge incident at each
vertex, and conversely. -/
theorem isLabelledPerfectMatching_iff_card_incident {end₁ end₂ : E → V} {M : Finset E}
    (loopless : ∀ e ∈ M, end₁ e ≠ end₂ e) :
    IsLabelledPerfectMatching end₁ end₂ M ↔ ∀ u, (incident end₁ end₂ u M).card = 1 := by
  simp only [IsLabelledPerfectMatching, degreeWithin_eq_card_incident_of_loopless _ _ _ _ loopless]

/-- The real indicator of a finite set of edge identities. -/
noncomputable def labelledEdgeIndicator (M : Finset E) (e : E) : ℝ := by
  classical
  exact if e ∈ M then 1 else 0

/-- The indicator of a selected edge is one. -/
@[simp] theorem labelledEdgeIndicator_apply_of_mem {M : Finset E} {e : E} (h : e ∈ M) :
    labelledEdgeIndicator M e = 1 := by
  classical
  simp [labelledEdgeIndicator, h]

/-- The indicator of an unselected edge is zero. -/
@[simp] theorem labelledEdgeIndicator_apply_of_not_mem {M : Finset E} {e : E} (h : e ∉ M) :
    labelledEdgeIndicator M e = 0 := by
  classical
  simp [labelledEdgeIndicator, h]

/-- The convex hull of labelled perfect-matching indicators in `E → ℝ`. -/
noncomputable def labelledPerfectMatchingPolytope (end₁ end₂ : E → V) : Set (E → ℝ) :=
  convexHull ℝ {x | ∃ M : Finset E, IsLabelledPerfectMatching end₁ end₂ M ∧
    x = labelledEdgeIndicator M}

/-- The generators of the labelled perfect-matching polytope are the indicators of perfect
matchings. -/
theorem labelledPerfectMatchingPolytope_eq_convexHull (end₁ end₂ : E → V) :
    labelledPerfectMatchingPolytope end₁ end₂ =
      convexHull ℝ {x | ∃ M : Finset E, IsLabelledPerfectMatching end₁ end₂ M ∧
        x = labelledEdgeIndicator M} := by
  rw [labelledPerfectMatchingPolytope]

/-- The indicator of a perfect matching belongs to its labelled perfect-matching polytope. -/
theorem labelledEdgeIndicator_mem_labelledPerfectMatchingPolytope {end₁ end₂ : E → V}
    {M : Finset E} (hM : IsLabelledPerfectMatching end₁ end₂ M) :
    labelledEdgeIndicator M ∈ labelledPerfectMatchingPolytope end₁ end₂ := by
  rw [labelledPerfectMatchingPolytope_eq_convexHull]
  exact subset_convexHull ℝ _ ⟨M, hM, rfl⟩

end EndpointMapMultigraph
