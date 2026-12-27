/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SmoothPreySwitching
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Tests for the smooth prey-switching model.

* The inverse hyperbolic tangent used in the definitions is `0` at `2` and at `-3`, two points
  outside `(-1, 1)`.
* Parameters `r₁ = 2`, `r₂ = 1`, `m = e = 1/2`, `q₁ = 1/2`, `q₂ = 1/4`:
  `artanh ((2 - 1) / (2 + 1)) = log 2 / 2`, the threshold is `k₀ = log 2 / 6`, and
  `1/10 < k₀ < 1`.
* Steep tradeoff `a_q = 1 ≥ q₂ / q₁ = 1/2`: at `k = 1` the coexistence state equals
  `(12/5 + log 2 / 10, 12/5 - 2 log 2 / 5, 3)`, is a steady state, has three positive densities
  and is linearly stable; at `k = 1/10` its alternative-prey density is not positive and it is
  not linearly stable.
* Shallow tradeoff `a_q = 1/4 < q₂ / q₁ = 1/2`: `k₀ < k₁`.
-/

namespace DomainsTest.Biology.Dynamics.SmoothPreySwitching

open Real Domains.Biology.Dynamics.SmoothPreySwitching

/-! ### Two values of the inverse hyperbolic tangent outside `(-1, 1)` -/

example : artanh 2 = 0 := by
  rw [artanh, Real.sqrt_eq_zero'.2 (by norm_num), Real.log_zero]

example : artanh (-3) = 0 := by
  rw [artanh, Real.sqrt_eq_zero'.2 (by norm_num), Real.log_zero]

/-! ### Parameters `r₁ = 2`, `r₂ = 1`, `m = e = 1/2`, `q₁ = 1/2`, `q₂ = 1/4` -/

lemma artanh_one_third : artanh ((2 - 1) / (2 + 1)) = log 2 / 2 := by
  have h : ((1 : ℝ) + (2 - 1) / (2 + 1)) / (1 - (2 - 1) / (2 + 1)) = 2 := by norm_num
  rw [artanh, h, log_sqrt zero_le_two]

lemma threshold_eq : positivityThreshold 2 1 (1 / 2) (1 / 2) (1 / 2) = log 2 / 6 := by
  rw [positivityThreshold, artanh_one_third]
  ring

lemma threshold_lt_one : positivityThreshold 2 1 (1 / 2) (1 / 2) (1 / 2) < 1 := by
  rw [threshold_eq]
  linarith [log_two_lt_d9]

lemma tenth_lt_threshold : 1 / 10 < positivityThreshold 2 1 (1 / 2) (1 / 2) (1 / 2) := by
  rw [threshold_eq]
  linarith [log_two_gt_d9]

/-! ### Steep tradeoff `a_q = 1` -/

example : coexistenceState 2 1 (1 / 2) (1 / 2) (1 / 2) (1 / 4) 1 1 =
    ![12 / 5 + log 2 / 10, 12 / 5 - 2 * log 2 / 5, 3] := by
  funext i
  fin_cases i <;> simp [coexistenceState, artanh_one_third] <;> ring

-- At `k = 1` the coexistence state is a positive, linearly stable steady state.
example : field 2 1 (1 / 2) (1 / 2) (1 / 2) (1 / 4) 1 1
      (coexistenceState 2 1 (1 / 2) (1 / 2) (1 / 2) (1 / 4) 1 1) = 0 ∧
    (∀ i, 0 < coexistenceState 2 1 (1 / 2) (1 / 2) (1 / 2) (1 / 4) 1 1 i) ∧
    (MetaMathlibExt.jacobianMatrix (field 2 1 (1 / 2) (1 / 2) (1 / 2) (1 / 4) 1 1)
      (coexistenceState 2 1 (1 / 2) (1 / 2) (1 / 2) (1 / 4) 1 1)).IsHurwitz := by
  obtain ⟨-, -, hF, -, -, hpos, hsteep, -⟩ := coexistence_stability (r₁ := 2) (r₂ := 1)
    (m := 1 / 2) (e := 1 / 2) (q₁ := 1 / 2) (q₂ := 1 / 4) (aq := 1) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨hF, hpos.2 threshold_lt_one, (hsteep (by norm_num)).2 threshold_lt_one⟩

-- At `k = 1/10 < k₀` the alternative-prey density is not positive and the state is not stable.
example : coexistenceState 2 1 (1 / 2) (1 / 2) (1 / 2) (1 / 4) 1 (1 / 10) 1 ≤ 0 ∧
    ¬ (MetaMathlibExt.jacobianMatrix (field 2 1 (1 / 2) (1 / 2) (1 / 2) (1 / 4) 1 (1 / 10))
      (coexistenceState 2 1 (1 / 2) (1 / 2) (1 / 2) (1 / 4) 1 (1 / 10))).IsHurwitz := by
  obtain ⟨-, -, -, -, -, hpos, hsteep, -⟩ := coexistence_stability (r₁ := 2) (r₂ := 1)
    (m := 1 / 2) (e := 1 / 2) (q₁ := 1 / 2) (q₂ := 1 / 4) (aq := 1) (k := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hnot : ¬ positivityThreshold 2 1 (1 / 2) (1 / 2) (1 / 2) < 1 / 10 :=
    not_lt.2 tenth_lt_threshold.le
  refine ⟨?_, fun h => hnot ((hsteep (by norm_num)).1 h)⟩
  by_contra h1
  refine hnot (hpos.1 fun i => ?_)
  fin_cases i
  · simp [coexistenceState, artanh_one_third]
    positivity
  · exact lt_of_not_ge h1
  · simp [coexistenceState]
    norm_num

/-! ### Shallow tradeoff `a_q = 1/4` -/

example : positivityThreshold 2 1 (1 / 2) (1 / 2) (1 / 2) <
    stabilityUpperBound 2 1 (1 / 2) (1 / 2) (1 / 2) (1 / 4) (1 / 4) := by
  obtain ⟨-, -, -, -, -, -, -, hshallow⟩ := coexistence_stability (r₁ := 2) (r₂ := 1)
    (m := 1 / 2) (e := 1 / 2) (q₁ := 1 / 2) (q₂ := 1 / 4) (aq := 1 / 4) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact (hshallow (by norm_num)).1

end DomainsTest.Biology.Dynamics.SmoothPreySwitching
