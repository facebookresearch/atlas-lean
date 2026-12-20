/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Compact nets in complete metric spaces
-/

public section

open Set

namespace Metric

/-- **Compact nets detect compactness.** A complete metric space $X$ is compact if and only if,
for every $\varepsilon > 0$, there is a compact subset $K$ of $X$ such that each point of $X$
is at distance strictly less than $\varepsilon$ from some point of $K$.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov, *Elementary Topology Problem Textbook*,
Problem 18.N, p. 99; the net convention is in §18′2, p. 98. -/
theorem compactSpace_iff_exists_isCompact_thickening_eq_univ (X : Type*) [MetricSpace X]
    [CompleteSpace X] : CompactSpace X ↔
      ∀ ε > (0 : ℝ), ∃ K : Set X, IsCompact K ∧ thickening ε K = univ := by
  rw [← isCompact_univ_iff]
  constructor
  · exact fun hX ε hε ↦ ⟨univ, hX, eq_univ_of_univ_subset (self_subset_thickening hε univ)⟩
  · intro h
    apply TotallyBounded.isCompact_of_isClosed _ isClosed_univ
    refine totallyBounded_iff.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK, hcover⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨F, hF, hKF⟩ := totallyBounded_iff.mp hK.totallyBounded (ε / 2) (half_pos hε)
    rw [← thickening_eq_biUnion_ball] at hKF
    refine ⟨F, hF, ?_⟩
    rw [← thickening_eq_biUnion_ball, ← hcover]
    exact (thickening_subset_of_subset _ hKF).trans (by
      simpa only [add_halves] using thickening_thickening_subset (ε / 2) (ε / 2) F)

end Metric
