/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ErdosProblem1048.Refutation

/-!
# Tests for the strict sublevel sets in Erdős problem 1048
-/

namespace MathlibExtTest.Analysis.ErdosProblem1048.Refutation

open Polynomial MathlibExt.Analysis.ErdosProblem1048Wanted

-- The negative statement supplies an actual counterexample with the required diameter bound.
example : ∃ (r : ℝ) (f : ℂ[X]), 0 < r ∧ r < 2 ∧ f.Monic ∧ f.degree ≥ 1 ∧
    (∀ z ∈ f.roots, ‖z‖ ≤ r) ∧ ∀ z ∈ openLevelSet f,
      Metric.ediam (connectedComponentIn (openLevelSet f) z) ≤ ENNReal.ofReal (2 - r) := by
  simpa only [conjecture, not_forall, exists_prop, not_exists, not_and, not_lt] using
    conjecture_refuted

-- A root of each counterexample polynomial witnesses nonemptiness.
example (r : ℝ) (n : ℕ) : (r : ℂ) ∈ openLevelSet (X ^ n - C ((r : ℂ) ^ n)) := by
  simp [openLevelSet]

-- The closed and strict sublevel sets can differ at the boundary.
example : (1 : ℂ) ∈ levelSet X ∧ (1 : ℂ) ∉ openLevelSet X := by
  simp [levelSet, openLevelSet]

end MathlibExtTest.Analysis.ErdosProblem1048.Refutation
