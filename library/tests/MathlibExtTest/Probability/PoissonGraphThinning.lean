/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PoissonGraphThinning
import Mathlib.Tactic.NormNum

/-! # Tests for thinning a Poisson point process by marks under a graph

With the constant intensity `Λ = 1` under the cap `Λ̄ = 2` on `[0, 3]`, the count of marks under
the graph up to time `1` has the Poisson law of mean `1`, and the counting process has independent
increments. -/

open MeasureTheory ProbabilityTheory Set MathlibExt.Probability.PoissonPointProcess
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.PoissonGraphThinning

-- The counting process of marks under the constant graph `Λ = 1`.
noncomputable def count (t : ℝ≥0) (η : Measure (ℝ × ℝ)) : ℕ :=
  ⌊(η {p : ℝ × ℝ | p.1 ≤ t ∧ p.2 ≤ 1}).toReal⌋₊

theorem count_law :
    HasLaw (fun η => count 1 η - count 0 η) (poissonMeasure 1)
      (poissonPointProcess
        ((volume.restrict (Icc (0 : ℝ) (3 : ℝ≥0))).prod
          (volume.restrict (Icc (0 : ℝ) (2 : ℝ≥0))))) := by
  have h := (countUnderGraph_inhomogeneousPoisson 3 2 (Λ := fun _ => 1) measurable_const
    (fun _ _ => zero_le_one) (fun _ _ => by norm_num)).2.2.2 0 1 (zero_le_one) (by norm_num)
  simpa [count] using h

theorem count_hasIndepIncrements :
    HasIndepIncrements count
      (poissonPointProcess
        ((volume.restrict (Icc (0 : ℝ) (3 : ℝ≥0))).prod
          (volume.restrict (Icc (0 : ℝ) (2 : ℝ≥0))))) :=
  (countUnderGraph_inhomogeneousPoisson 3 2 (Λ := fun _ => 1) measurable_const
    (fun _ _ => zero_le_one) (fun _ _ => by norm_num)).2.2.1

end MathlibExtTest.Probability.PoissonGraphThinning
