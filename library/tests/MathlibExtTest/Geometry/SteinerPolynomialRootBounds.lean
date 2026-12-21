/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinerPolynomialRootBounds

/-!
# Tests for the circumradius and the Steiner polynomial
-/

open MathlibExt.Geometry.SteinerPolynomialRootBoundsOWR1394Problem001Wanted
open MeasureTheory Pointwise

example {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {f : Polynomial ℝ}
    (hf : IsSteinerPolynomial K f) : f.eval 0 = (volume K).toReal := by
  simpa [Set.zero_smul_set, Metric.nonempty_closedBall.mpr (zero_le_one : (0 : ℝ) ≤ 1)]
    using hf 0 le_rfl

example {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) : circumradius {c} = 0 := by
  let R := {r : ℝ | ∃ x, ({c} : Set _) ⊆ Metric.closedBall x r}
  have h0 : 0 ∈ R := ⟨c, Set.singleton_subset_iff.mpr (by simp)⟩
  have hl : 0 ∈ lowerBounds R := by
    rintro r ⟨x, hx⟩
    exact dist_nonneg.trans (Metric.mem_closedBall.mp (hx (Set.mem_singleton c)))
  exact (IsLeast.csInf_eq (show IsLeast R 0 from ⟨h0, hl⟩))

example : ¬ steinerRootBounds := steinerRootBounds_refuted
