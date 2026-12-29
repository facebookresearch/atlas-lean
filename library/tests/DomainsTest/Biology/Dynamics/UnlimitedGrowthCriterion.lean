/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.UnlimitedGrowthCriterion
import Mathlib.Tactic

/-! Tests for `Domains.Biology.Dynamics.UnlimitedGrowthCriterion`.

* `eNorm` is the Euclidean norm: `eNorm 2 ![3, 4] = 5`, while the supremum norm of `![3, 4]`, the
  norm Mathlib puts on `Fin 2 → ℝ`, is `4`.
* `eNorm` is nonnegative and absolutely homogeneous.
-/

open WantedExt.Biology.UnlimitedGrowthCriterionWanted

namespace DomainsTest.Biology.Dynamics.UnlimitedGrowthCriterion

example : eNorm 2 ![3, 4] = 5 := by
  unfold WantedExt.Biology.UnlimitedGrowthCriterionWanted.eNorm
  rw [Fin.sum_univ_two]
  norm_num

example : ‖(![3, 4] : Fin 2 → ℝ)‖ = 4 := by
  simp [Pi.norm_def, Fin.univ_succ]
  norm_num

example {d : ℕ} (x : Fin d → ℝ) : 0 ≤ eNorm d x := Real.sqrt_nonneg _

example {d : ℕ} (c : ℝ) (x : Fin d → ℝ) : eNorm d (c • x) = |c| * eNorm d x := by
  unfold WantedExt.Biology.UnlimitedGrowthCriterionWanted.eNorm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

end DomainsTest.Biology.Dynamics.UnlimitedGrowthCriterion
