/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.IndividualBasedIntensities
import Mathlib.Tactic.NormNum

/-! # Tests for the domination of event intensities in individual-based population models

For a population of three individuals, an intensity at most `1/2` gives a global intensity at
most `3/2`, and an interaction kernel at most `1` gives a global intensity at most `9`. -/

open Domains.Biology.PopulationDynamics.IndividualBasedIntensities

namespace DomainsTest.Biology.PopulationDynamics.IndividualBasedIntensities

-- Three individuals born at times `0`, `1` and `2`, with no characteristics.
noncomputable def pop : Fin 3 → ℝ × Unit := fun k => ((k : ℕ), ())

example (lam : ℝ → ℝ × Unit → ℝ) (hlam : ∀ t I, lam t I ≤ 1 / 2) :
    ∑ k, lam 1 (pop k) ≤ 3 / 2 := by
  have h := (globalIntensity_le pop 2).1 lam (1 / 2) (fun t _ I => hlam t I) 1 (by norm_num)
  norm_num at h
  exact h

example (W : ℝ → ℝ × Unit → ℝ × Unit → ℝ) (hW : ∀ t I J, W t I J ≤ 1) :
    ∑ k, ∑ j, W 0 (pop k) (pop j) ≤ 9 := by
  have h := (globalIntensity_le pop 1).2 W 1 (fun t _ I J => hW t I J) 0 (by norm_num)
  norm_num at h
  exact h

end DomainsTest.Biology.PopulationDynamics.IndividualBasedIntensities
