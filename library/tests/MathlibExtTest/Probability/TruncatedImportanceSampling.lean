/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TruncatedImportanceSampling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.NormNum

/-!
# Tests for truncated importance sampling with bias correction

* Two actions, a uniform behaviour distribution and a target concentrated on the first action,
  with level `1`: the truncated part and the correction part each carry half of `f true`.
* The decomposition for a vector-valued function.
-/

namespace MathlibExtTest.Probability.TruncatedImportanceSampling

open MathlibExt.Probability

/-- The target distribution: all its mass on `true`. -/
private def target : Bool → ℝ := fun b => if b then 1 else 0

/-- The uniform behaviour distribution. -/
private noncomputable def behaviour : Bool → ℝ := fun _ => 1 / 2

private theorem target_nonneg : ∀ a, 0 ≤ target a := fun a => by
  cases a <;> norm_num [target]

private theorem target_ac : ∀ a, 0 < target a → 0 < behaviour a := fun _ _ => by
  norm_num [behaviour]

-- With level `1`, the truncated part is half of `f true`: the ratio is `2` on `true`, truncated
-- to `1`, and `0` on `false`.
example (f : Bool → ℝ) :
    ∑ a, (behaviour a * min 1 (target a / behaviour a)) • f a = 1 / 2 * f true := by
  simp only [Fintype.sum_bool, behaviour, target, smul_eq_mul]
  norm_num

-- With level `1`, the correction part is the other half: the weight `1 - 1/2` on `true`, and the
-- term on `false` vanishes because the target gives it no mass.
example (f : Bool → ℝ) :
    ∑ a, (target a * max (1 - 1 / (target a / behaviour a)) 0) • f a = 1 / 2 * f true := by
  simp only [Fintype.sum_bool, behaviour, target, smul_eq_mul]
  norm_num

-- The decomposition for a function with values in the plane.
example (f : Bool → ℝ × ℝ) :
    ∑ a, target a • f a = ∑ a, (behaviour a * min 1 (target a / behaviour a)) • f a +
      ∑ a, (target a * max (1 - 1 / (target a / behaviour a)) 0) • f a :=
  (truncated_importance_sampling_bias_correction behaviour target target_nonneg target_ac
    zero_le_one f).2.1

-- The truncated weight is at most the level, and the correction weight at most one.
example (a : Bool) :
    min 1 (target a / behaviour a) ≤ 1 ∧ max (1 - 1 / (target a / behaviour a)) 0 ≤ 1 :=
  have h := (truncated_importance_sampling_bias_correction behaviour target target_nonneg target_ac
    zero_le_one (fun _ => (0 : ℝ))).2.2 a
  ⟨h.1.2, h.2.2⟩

-- The behaviour weights need not be nonnegative off the target's support: with weight `-1` on
-- `false`, where the target has no mass, the decomposition still holds.
example (f : Bool → ℝ) :
    let μ : Bool → ℝ := fun a => if a then 1 else -1
    ∑ a, target a • f a = ∑ a, (μ a * min 1 (target a / μ a)) • f a +
      ∑ a, (target a * max (1 - 1 / (target a / μ a)) 0) • f a :=
  (truncated_importance_sampling_bias_correction (fun a => if a then 1 else -1) target
    target_nonneg (fun a h => by cases a <;> simp_all [target]) zero_le_one f).2.1

-- At level `0` the truncated part vanishes and the correction part is the whole target expectation.
example (f : Bool → ℝ) :
    ∑ a, (behaviour a * min 0 (target a / behaviour a)) • f a = 0 := by
  simp only [Fintype.sum_bool, behaviour, target, smul_eq_mul]
  norm_num

end MathlibExtTest.Probability.TruncatedImportanceSampling
