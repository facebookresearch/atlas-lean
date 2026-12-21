/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PoissonLogmeanChernoff
import Mathlib.Tactic

open Real InformationTheory

-- At rates 1 and e the optimal tilted rate is e−1, neither endpoint, and the
-- optimum is strictly better than the zero tilt (whose exponent is zero).
example : let b := exp 1
    let u := log (b-1)
    let J := fun t : ℝ => (1-t)+t*b-exp t
    u ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < J u := by
  intro b u J
  have gt : 1 < b := one_lt_exp_iff.mpr zero_lt_one
  have h := poisson_logmean_chernoff 1 b zero_lt_one gt
  have incl := h.2.1; have upper := h.2.2.2.2 0
  have lb : log b = 1 := by simp [b]
  simp only [div_one,lb,mul_one,one_mul] at incl upper
  refine ⟨incl,?_⟩
  have ne := fun eq => incl.1.ne (upper.2.mp eq)
  simpa only [zero_mul,one_mul,exp_zero,sub_zero,add_zero,sub_self] using lt_of_le_of_ne upper.1 ne
