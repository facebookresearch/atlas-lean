/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.UtilityContinuity

/-!
# Tests for the continuity of the utility and the error of truncated planning

* The identity utility, which is `1`-Lipschitz: the planning error at step `n` is at most
  `κ γ^n`, with `κ = R / (1 - γ) + B`.
* The squared utility `f(x) = -x²` of the source's Appendix C.2, with zero rewards and the
  terminal value `1`: at no step is the planning error bounded uniformly over the stocks.
-/

open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.Algorithms.Lean.MDP.UtilityContinuity

/-- **The identity utility.** For `f(x) = x` the planning error at step `n` is at most
`κ γ^n`. -/
example {γ R B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : 0 ≤ R) (hB : 0 ≤ B) (n : ℕ) :
    PlanningErrorLE id γ R B n ((R / (1 - γ) + B) * γ ^ n) :=
  ((planning_error_le_tfae measurable_id hγ0 hγ1 hR hB n _).out 1 2).1 fun _ _ h => h

/-- **The squared utility of the source's Appendix C.2.** For `f(x) = -x²`, rewards bounded by
`0` and terminal values bounded by `1`, no bound `ε` on the planning error at step `n` holds for
all stocks: the two arguments `c + γ^n` and `c` give values that differ by `2 c γ^n + γ^(2n)`. -/
example {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ) (ε : ℝ) :
    ¬ PlanningErrorLE (fun x => -x ^ 2) γ 0 1 n ε := by
  intro h
  have hm : Measurable fun x : ℝ => -x ^ 2 := (measurable_id.pow_const 2).neg
  have hosc := ((planning_error_le_tfae hm hγ0.le hγ1 le_rfl zero_le_one n ε).out 1 2).2 h
  have hγn : 0 < γ ^ n := pow_pos hγ0 n
  set c := (|ε| + 1) / (2 * γ ^ n)
  have hc : 0 ≤ c := by positivity
  have hxy : |(c + γ ^ n) - c| ≤ (0 / (1 - γ) + 1) * γ ^ n := by
    rw [add_sub_cancel_left, abs_of_pos hγn, zero_div, zero_add, one_mul]
  have key := hosc (c + γ ^ n) c hxy
  have h2c : 2 * c * γ ^ n = |ε| + 1 := by
    simp only [c]
    field_simp
  have heq : -(c + γ ^ n) ^ 2 - -c ^ 2 = -(2 * c * γ ^ n + (γ ^ n) ^ 2) := by ring
  rw [heq, abs_neg, abs_of_nonneg (by positivity)] at key
  nlinarith [le_abs_self ε, sq_nonneg (γ ^ n)]

end CSLibExtTest.Algorithms.Lean.MDP.UtilityContinuity
