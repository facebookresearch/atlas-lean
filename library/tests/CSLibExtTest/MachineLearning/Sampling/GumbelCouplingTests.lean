/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sampling.GumbelCoupling
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for the Gumbel coupling of two models

* For two tokens, logits $(0, 0)$ and $(\log 3, 0)$, with laws $(1/2, 1/2)$ and $(3/4, 1/4)$, the
  agreement formula gives $3/4$.
* With independent noise with the Gumbel distribution function of scale $1$, the two samplers agree
  with probability $3/4$.
* For the same laws the bound $\sum_y \min(p_y, q_y) / \sum_y \max(p_y, q_y)$ is $3/5$.

The second example assumes independent noise with the Gumbel distribution function of scale $1$.
-/

namespace CSLibExtTest.MachineLearning.Sampling.GumbelCoupling

open MeasureTheory ProbabilityTheory Real Cslib.MachineLearning.GumbelTopOrder
  Cslib.MachineLearning.Sampling.GumbelCoupling

/-- For two tokens, logits $(0, 0)$ and $(\log 3, 0)$, the agreement formula gives $3/4$. -/
example :
    ∑ y : Fin 2, 1 / ∑ z, max (exp ((![0, 0] z - ![(0 : ℝ), 0] y) / 1))
      (exp ((![log 3, 0] z - ![log 3, (0 : ℝ)] y) / 1)) = 3 / 4 := by
  have h3 : exp (log 3) = 3 := exp_log (by norm_num)
  have h3' : exp (-log 3) = 1 / 3 := by rw [exp_neg, h3]; norm_num
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, sub_zero, zero_sub, div_one, exp_zero, h3, h3']
  norm_num

/-- With independent noise with the Gumbel distribution function of scale $1$, the samplers of the
logits $(0, 0)$ and $(\log 3, 0)$ agree with probability $3/4$. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (ε : Fin 2 → Ω → ℝ)
    (hmeas : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 1 x) :
    P.real {ω | ∃ y, IsTopOrder (fun k => ![0, 0] k + ε k ω) [y] ∧
      IsTopOrder (fun k => ![log 3, 0] k + ε k ω) [y]} = 3 / 4 := by
  rw [measureReal_agree _ _ ε hmeas hind hcdf]
  have h3 : exp (log 3) = 3 := exp_log (by norm_num)
  have h3' : exp (-log 3) = 1 / 3 := by rw [exp_neg, h3]; norm_num
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, sub_zero, zero_sub, div_one, exp_zero, h3, h3']
  norm_num

/-- For the laws $(1/2, 1/2)$ and $(3/4, 1/4)$ of the logits $(0, 0)$ and $(\log 3, 0)$, the bound
$\sum_y \min(p_y, q_y) / \sum_y \max(p_y, q_y)$ is $3/5$. -/
example :
    (∑ y : Fin 2, min (exp (![(0 : ℝ), 0] y / 1) / ∑ z, exp (![(0 : ℝ), 0] z / 1))
        (exp (![log 3, (0 : ℝ)] y / 1) / ∑ z, exp (![log 3, (0 : ℝ)] z / 1))) /
      ∑ y : Fin 2, max (exp (![(0 : ℝ), 0] y / 1) / ∑ z, exp (![(0 : ℝ), 0] z / 1))
        (exp (![log 3, (0 : ℝ)] y / 1) / ∑ z, exp (![log 3, (0 : ℝ)] z / 1)) = 3 / 5 := by
  have h3 : exp (log 3) = 3 := exp_log (by norm_num)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, div_one, exp_zero, h3]
  norm_num

end CSLibExtTest.MachineLearning.Sampling.GumbelCoupling
