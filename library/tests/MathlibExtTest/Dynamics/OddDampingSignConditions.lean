/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.OddDampingSignConditions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for the inner and outer sign conditions

* `x ↦ x ^ 3 - x` satisfies the monotonicity condition with `α = 1`, hence the sign conditions.
* `x ↦ x` satisfies neither: it has no positive zero.
-/

open Filter MathlibExt.Dynamics

namespace MathlibExtTest.Dynamics.OddDampingSignConditions

-- `x ^ 3 - x` is eventually at least `1`, so its lower limit at `+∞` is positive.
theorem zero_lt_liminf_cube_sub :
    (0 : EReal) < liminf (fun x : ℝ => ((x ^ 3 - x : ℝ) : EReal)) atTop := by
  have h : ∀ᶠ x : ℝ in atTop, (1 : EReal) ≤ ((x ^ 3 - x : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have h1 : 3 ≤ x ^ 2 - 1 := by nlinarith
    have h2 : 6 ≤ x * (x ^ 2 - 1) := by nlinarith
    have h3 : (1 : ℝ) ≤ x ^ 3 - x := by nlinarith
    exact_mod_cast h3
  exact lt_of_lt_of_le (by norm_num) (le_liminf_of_le (by isBoundedDefault) h)

-- `x ^ 3 - x` satisfies the monotonicity condition with `α = 1`.
theorem satisfiesMonotonicityCondition_cube_sub :
    SatisfiesMonotonicityCondition (fun x => x ^ 3 - x) := by
  refine ⟨fun x => by ring, ⟨1, one_pos, by norm_num, fun x hx hx1 => ?_, fun x hx => ?_, ?_⟩,
    zero_lt_liminf_cube_sub⟩
  · show x ^ 3 - x < 0
    have h1 : 0 < 1 - x ^ 2 := by nlinarith
    nlinarith [mul_pos hx h1]
  · show 0 < x ^ 3 - x
    have h1 : 0 < x ^ 2 - 1 := by nlinarith
    nlinarith [mul_pos (by linarith : (0 : ℝ) < x) h1]
  · intro a ha b hb hab
    simp only [Set.mem_Ioi] at ha hb
    show a ^ 3 - a ≤ b ^ 3 - b
    have h1 : 0 ≤ a ^ 2 + a * b + b ^ 2 - 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) h1]

example : SatisfiesSignConditions (fun x => x ^ 3 - x) :=
  satisfiesMonotonicityCondition_cube_sub.satisfiesSignConditions

example : ¬ SatisfiesSignConditions (fun x => x) := by
  rintro ⟨-, ⟨α, -, hα, -, hfα, -, -, -⟩, -⟩
  exact hα.ne' hfα

end MathlibExtTest.Dynamics.OddDampingSignConditions
