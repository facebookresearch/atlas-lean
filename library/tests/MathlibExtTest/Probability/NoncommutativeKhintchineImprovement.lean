/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NoncommutativeKhintchineImprovement

/-!
# Testing the failure of a fixed Khintchine bound
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator
open MathlibExt.Probability.NoncommutativeKhintchineImprovementAMR27Problem0401Wanted

/-- Even the fixed multiplier ten fails for some finite symmetric Gaussian series. -/
example : ∃ (d n : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℝ),
    (∀ k, (A k).IsSymm) ∧ 10 * (sigma A + Real.sqrt (Real.log d) * sigmaStar A) <
      ∫ g, ‖∑ k, g k • A k‖ ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  by_contra! h
  apply noncommutativeKhintchineImprovement_refuted
  exact ⟨10, fun d n A hA => h d n A hA⟩
