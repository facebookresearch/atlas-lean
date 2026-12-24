/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PoissonExponentialPosterior
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped ENNReal

-- Prior rate one and count two: evidence 1/8, posterior mean 3/2 and variance 3/4.
-- The integer plug-in estimate two pays an extra 1/4 in posterior squared error.
example : let J := (expMeasure 1).withDensity (fun x : ℝ => if 0 ≤ x then
      ENNReal.ofReal (exp (-x)*x^2 / (2 : ℕ).factorial) else 0)
    J Set.univ = ENNReal.ofReal (1/8) ∧
      (∫ x, (x-(3/2:ℝ))^2 ∂gammaMeasure 3 2) = 3/4 ∧
      (∫ x, (x-2)^2 ∂gammaMeasure 3 2) = 1 := by
  intro J
  have h := poisson_exponential_posterior 1 zero_lt_one 2
  refine ⟨?_,?_,?_⟩
  · convert h.2.2.1 using 1; norm_num
  · convert h.2.2.2 (3/2) using 1 <;> norm_num
  · convert h.2.2.2 2 using 1 <;> norm_num
