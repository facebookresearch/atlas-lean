/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.BlackScholesCallPDE
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the calendar-time Black–Scholes equation -/

open Premium ProbabilityTheory Real Set
open MathlibExt.Probability.Finance.BlackScholes MathlibExt.Probability.Finance.BlackScholesGreeks

namespace PremiumTest

-- At t = 0, K = s = σ = T = 1 and r = 1/2, we have d₁ = 1 and d₂ = 0.
-- The right derivative in calendar time has the opposite sign to that in remaining time.
example : derivWithin (fun u ↦ C 1 (1 / 2) 1 1 u 1) (Ici 0) 0 =
    -gaussianPDFReal 0 1 1 / 2 - exp (-(1 / 2)) / 4 := by
  have h := (pde 1 (1 / 2) 1 1 zero_lt_one (by norm_num) zero_lt_one zero_lt_one).2.2.2.2
  have right := (h 0 ⟨le_rfl, zero_lt_one⟩ 1 zero_lt_one).1
  rw [right.derivWithin (uniqueDiffWithinAt_Ici 0)]
  norm_num [theta, C, delta, gamma, blackScholesCall, blackScholesDelta, d2, d1,
    cdf_gaussianReal_zero]
  ring

-- Gamma is strictly positive before maturity, even at zero rate.
example {s : ℝ} (hs : 0 < s) : 0 < deriv (deriv (C 1 0 1 2 1)) s := by
  rw [(spot 0 zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) < 2) hs).2.deriv]
  exact div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
    (mul_pos hs (mul_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))))

-- Both the first and second spot terms contribute at the interior point (1, 2).
example : deriv (fun u ↦ C 1 1 1 2 u 2) 1 + 2 * deriv (C 1 1 1 2 1) 2 +
    2 * deriv (deriv (C 1 1 1 2 1)) 2 = C 1 1 1 2 1 2 := by
  have h := (pde 1 1 1 2 zero_lt_one zero_lt_one zero_lt_one (by norm_num)).2.2.2.2
  have eq := (h 1 (by norm_num) 2 (by norm_num)).2.2.2
  norm_num at eq
  exact eq

end PremiumTest
