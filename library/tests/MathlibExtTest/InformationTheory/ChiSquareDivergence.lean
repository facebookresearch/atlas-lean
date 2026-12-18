/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ChiSquareDivergence
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-! # Tests for the Pearson chi-square divergence -/

namespace MathlibExtTest.InformationTheory.ChiSquareDivergence

open MathlibExt.InformationTheory.ChiSquareDivergence MathlibExt.InformationTheory.FDivergence
  MathlibExt.InformationTheory.RenyiDivergence
open scoped ENNReal

-- A probability distribution has divergence `0` from itself: `∑ p(x)² / p(x) = ∑ p(x) = 1`.
example {X : Type*} (p : PMF X) : chiSquareDiv p p = 0 := by
  rw [chiSquareDiv_eq_tsum_sub_one]
  have h (x : X) : p x ^ 2 / p x = p x := by
    rcases eq_or_ne (p x) 0 with h0 | h0
    · simp [h0]
    · rw [sq, ENNReal.mul_div_cancel_right h0 (p.apply_ne_top x)]
  simp [h, p.tsum_coe]

-- Two point masses at different points: the support of the first is not inside that of the
-- second, so the divergence is infinite.
example : chiSquareDiv (PMF.pure true) (PMF.pure false) = ∞ :=
  chiSquareDiv_eq_top_of_not_support_subset (by simp [Function.support, PMF.pure_apply])

-- The fair coin against the `(1/4, 3/4)` coin: `(1/4)(2 - 1)² + (3/4)(2/3 - 1)² = 1/3`.
example : chiSquareDiv (fun _ : Bool => ENNReal.ofReal (1 / 2))
    (fun b => ENNReal.ofReal (if b then 1 / 4 else 3 / 4)) = ENNReal.ofReal (1 / 3) := by
  rw [chiSquareDiv_eq_fDiv (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top)
    (fun b h => by cases b <;> norm_num at h)]
  congr 1
  simp only [fDiv, Fintype.sum_bool, ite_true]
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

-- For the two point masses, the Rényi divergence of order `2` is infinite too:
-- `exp D₂ = 1 + χ² = ∞`.
example : EReal.exp (renyiDiv (PMF.pure true).toMeasure (PMF.pure false).toMeasure 2) = ∞ := by
  rw [exp_renyiDiv_two, chiSquareDiv_eq_top_of_not_support_subset
    (by simp [Function.support, PMF.pure_apply]), add_top]

end MathlibExtTest.InformationTheory.ChiSquareDivergence
