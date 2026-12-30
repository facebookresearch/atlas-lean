/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.UrnBallMonotonicity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the monotonicity of the urn-ball share functions

* At `a = 1` the offer function is increasing.
* With `r = 1/2`, `σ = 1/4` and `λ₁ = 1/2`, the bound `(r + σ)/λ₁ > f(1)` holds, so `g`
  decreases at `a = 1`.
-/

open Real WantedExt.Economics.UrnBallHiringEmploymentWanted
open Domains.Economics.Labor.UrnBallMonotonicity

namespace DomainsTest.Economics.Labor.UrnBallMonotonicity

-- At `a = 1` the offer function is increasing.
example (C S : ℝ) (hC : 0 < C) (hS : 0 < S) :
    0 < deriv (urnBallHiringEmployment C S hC hS).1.offerValue 1 :=
  (monotonicity_of_share_functions C S hC hS 1 one_pos).1

-- With `r = 1/2`, `σ = 1/4` and `λ₁ = 1/2`: `f(1) = (1 - e⁻¹)(e - 2) < 3/2`, so `g` decreases.
example (C S : ℝ) (hC : 0 < C) (hS : 0 < S) :
    deriv (fun x => (1 / 2 + 1 / 4 + 1 / 2 *
        (urnBallHiringEmployment C S hC hS).1.applicantHireProb x) *
      (1 / (urnBallHiringEmployment C S hC hS).1.offerValue x -
        1 / (urnBallHiringEmployment C S hC hS).1.hireProb x)) 1 < 0 := by
  refine (monotonicity_of_share_functions C S hC hS 1 one_pos).2.2.2.2 _ _ _ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  rw [(urnBallHiringEmployment C S hC hS).2.2.2.2.1 1 zero_le_one,
    (urnBallHiringEmployment C S hC hS).2.2.1 1 one_pos]
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hn : 0 < exp (-1) := exp_pos _
  norm_num
  nlinarith

end DomainsTest.Economics.Labor.UrnBallMonotonicity
