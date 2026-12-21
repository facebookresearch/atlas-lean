/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Kinetics.AutocatalyticReactorComparison
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Numerical and boundary checks for autocatalytic reactor conversion

The numerical checks at rate and residence time one with feeds `(99/100, 1/100)` compute the
outlets, steady-state residual and conversion bounds independently. A volume-balance example
then applies the combined benchmark at flow and volume two. Non-unit-total feeds separately
test the initial condition and root selection.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.AutocatalyticReactorComparison

-- Cross-multiplication tests the denominator in the logistic solution at the benchmark.
private theorem outlet_check : pfrOutletA 1 (99/100) (1/100) 1 = 99 / (99 + Real.exp 1) := by
  norm_num [pfrOutletA]
  field_simp

-- Start from the outlet rather than from the conversion bound.
private theorem conversion_lt_check : pfrConversion 1 (99/100) (1/100) 1 < 0.017 := by
  rw [pfrConversion, outlet_check]
  have he := Real.exp_one_lt_d9
  have hd : 0 < 99 + Real.exp 1 := by positivity
  field_simp [hd]
  linarith

-- Evaluate the radical itself, independently of the steady-state characterization.
private theorem tank_outlet_check : cstrOutletA 1 (99/100) (1/100) 1 = 9/10 := by
  norm_num [cstrOutletA, Real.sqrt_div]

example : let x := cstrOutletA 1 (99/100) (1/100) 1
    (99/100 - x) - 1 * 1 * x * (99/100 + 1/100 - x) = 0 ∧ x^2 - 2*x + 99/100 = 0 := by
  rw [tank_outlet_check]
  norm_num

private theorem tank_conversion_check : 0.09 < cstrConversion 1 (99/100) (1/100) 1 := by
  rw [cstrConversion, tank_outlet_check]
  norm_num

example : pfrConversion 1 (99/100) (1/100) 1 < cstrConversion 1 (99/100) (1/100) 1 :=
  conversion_lt_check.trans ((by norm_num : (0.017 : ℝ) < 0.09).trans tank_conversion_check)

-- A positive time with non-unit total and rate checks the exponent `k * (cAf + cBf) * τ`.
-- For these feeds, the tank at quarter time has roots 1 and 4; only 1 is admissible.
example : pfrOutletA 2 2 1 0 = 2 ∧ pfrOutletA 2 2 1 (1/2) = 6 / (2 + Real.exp 3) ∧
    cstrOutletA 2 2 1 (1/4) = 1 := by
  norm_num [pfrOutletA, cstrOutletA, Real.sqrt_div]

-- At volume and flow two, apply the benchmark to a profile and an arbitrary admissible
-- steady state. The volume derivative has a factor of `1/2`, but the residence time is one.
example {c : ℝ → ℝ} {x : ℝ} (h0 : c 0 = 99 / 100)
    (hc : ∀ v ∈ Set.Icc 0 2, HasDerivWithinAt c ((1 / 2) * (-c v * (1 - c v)))
      (Set.Icc 0 2) v) (hx : x ∈ Set.Icc 0 (99 / 100)) (hbal : 99 / 100 - x = x * (1 - x)) :
    c 2 = 99 / (99 + Real.exp 1) ∧ x = 9 / 10 ∧
      1 - c 2 / (99 / 100) < 1 - x / (99 / 100) := by
  obtain ⟨hout, _, _, hsteady, _, _, hlt⟩ :=
    stirredTank_outperforms_plugFlow_benchmark (Q := 2) (V := 2) (by norm_num) (by norm_num) h0
      (fun v hv ↦ by simpa only [smul_eq_mul, one_div] using hc v hv)
  rw [(hsteady x).mp ⟨hx, hbal⟩]
  exact ⟨hout, rfl, hlt⟩

-- The formula bridge is algebraic, not a positivity theorem: at time zero with zero
-- total and nonzero initial parameter its two totalized expressions are still equal.
example : pfrOutletA 2 1 (-1) 0 = MathlibExt.Biology.Dynamics.Logistic.logistic 0 0 1 0 := by
  simpa only [add_neg_cancel, mul_zero, neg_zero] using pfrOutletA_eq_logistic 2 1 (-1) 0

end Domains.Chemistry.Kinetics.AutocatalyticReactorComparison
