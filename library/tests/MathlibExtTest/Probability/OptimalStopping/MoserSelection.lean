/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OptimalStopping.MoserSelection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for Moser's selection problem

* The first four best gains.
* The rule that keeps the first of two values gains $1/2$.
* With two draws, the first threshold is $1/2$.
* For one draw both bounds are equal.
* The integral that stands for the expected larger of two uniform values is $2/3$.
-/

open MathlibExt.Probability.OptimalStopping.MoserSelection

/-- **The first best gains: $V_1 = 1/2$, $V_2 = 5/8$, $V_3 = 89/128$ and $V_4 = 24305/32768$.** -/
theorem value_small :
    value 1 = 1 / 2 ∧ value 2 = 5 / 8 ∧ value 3 = 89 / 128 ∧ value 4 = 24305 / 32768 := by
  norm_num [value]

-- The rule for two draws that keeps the first value.
private noncomputable def keepFirst : Rule 2 :=
  .draw (fun _ => true) fun _ => .draw (fun _ => true) fun _ => .done

/-- **Keeping the first of two values gains $1/2$, less than $V_2 = 5/8$.** -/
theorem gain_keepFirst : gain keepFirst = 1 / 2 ∧ gain keepFirst < value 2 := by
  have h : gain keepFirst = 1 / 2 := by
    simp only [keepFirst, gain, ite_true]
    rw [integral_id]
    norm_num
  refine ⟨h, ?_⟩
  rw [h]
  norm_num [value]

/-- **With two draws, the threshold rule keeps the first value exactly when it is at least
$1/2$.** -/
theorem threshold_two :
    ∃ next, threshold 2 = .draw (fun y => decide (1 / 2 ≤ y)) next := by
  refine ⟨fun _ => threshold 1, ?_⟩
  simp only [threshold]
  norm_num [value]

/-- **For one draw, both bounds on $1 - V_1$ equal $1/2$.** -/
theorem bounds_one :
    2 / ((1 : ℕ) + 3 + 4 / 3 * Real.log (((1 : ℕ) + 2) / 3)) = (1 : ℝ) / 2 ∧
    2 / (((1 : ℕ) : ℝ) + 3) = (1 : ℝ) / 2 ∧ 1 - value 1 = 1 / 2 := by
  norm_num [value]

/-- **$\int_0^1 (1 - x^2)\,dx = 2/3$, which stands for the expected larger of two uniform values,
is more than $V_2 = 5/8$.** -/
theorem expected_max_two : ∫ x in (0 : ℝ)..1, (1 - x ^ 2) = 2 / 3 ∧ value 2 < 2 / 3 := by
  refine ⟨by norm_num [integral_one_sub_pow 2], by norm_num [value]⟩
