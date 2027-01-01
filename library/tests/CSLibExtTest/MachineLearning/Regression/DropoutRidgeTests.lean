/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Regression.DropoutRidge
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for dropout in linear regression

* Two independent masks that keep each of two features with probability $1/2$, under the uniform
  law on the pairs of outcomes of two fair coins, for one example with the inputs $(1, 2)$, the
  response $1$ and the weights $(1, 1)$: the masks satisfy the conditions on their means, and the
  mean loss is $9$, the dropout objective: $(1 - 3)^2 + (1 \cdot 1 + 1 \cdot 4)$.
* One feature with the inputs $(1, 1)$ and the responses $(1, 3)$: for $0 < q < 1$ the dropout
  estimate is $2q$, $q$ times the least-squares estimate $2$.
* With one example of response $1$ and the keep probability $1/2$: ridge regression with the
  coefficient $1$ fits $1/2$ and $4/5$ with the features $1$ and $2$, and dropout fits $1/2$ with
  both.

The one-feature example assumes $0 < q < 1$; every other hypothesis of the theorems is proved for
these examples.
-/

namespace Cslib.MachineLearning.DropoutRidge

open MeasureTheory Matrix

-- The weights `1/4` of the pairs of outcomes of two coins sum to `1`.
private lemma sum_quarter : ∑ _a : Bool × Bool, (1 / 4 : ENNReal) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  norm_num
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

-- The uniform law on the pairs of outcomes of two coins.
private noncomputable abbrev coins : Measure (Bool × Bool) :=
  (PMF.ofFintype (fun _ => 1 / 4) sum_quarter).toMeasure

-- Integrals under the uniform law on the pairs of outcomes.
private lemma integral_coins (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂coins =
      (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.ofFintype_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num
  ring

-- The masks: the first coin keeps the first feature, the second coin the second.
private def masks (ω : Bool × Bool) (_k : Fin 1) (j : Fin 2) : ℝ :=
  if (if j = 0 then ω.1 else ω.2) then 1 else 0

-- Two independent masks of keep probability `1/2`: the mean loss is the dropout objective.
example : ∫ ω, ∑ k, (![(1 : ℝ)] k - (1 / 2 : ℝ)⁻¹ * ∑ j, masks ω k j * !![(1 : ℝ), 2] k j *
      ![(1 : ℝ), 1] j) ^ 2 ∂coins = 9 ∧
    dropoutObjective !![(1 : ℝ), 2] ![1] (1 / 2) ![1, 1] = 9 := by
  have hint : ∀ f : Bool × Bool → ℝ, Integrable f coins := fun f => .of_finite
  have h := expected_dropout_loss coins !![(1 : ℝ), 2] ![1] ![1, 1] (by norm_num : (0 : ℝ) < 1 / 2)
    masks (fun _ _ => hint _) (fun _ _ _ => hint _)
    (fun k j => by fin_cases k; fin_cases j <;> simp [integral_coins, masks] <;> norm_num)
    (fun k j => by fin_cases k; fin_cases j <;> simp [integral_coins, masks] <;> norm_num)
    (fun k j l hjl => by
      fin_cases k; fin_cases j <;> fin_cases l <;> simp_all [integral_coins, masks] <;> norm_num)
  have hJ : dropoutObjective !![(1 : ℝ), 2] ![1] (1 / 2) ![1, 1] = 9 := by
    simp [dropoutObjective, LeastSquares.rss, dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨h.trans hJ, hJ⟩

-- One feature: the dropout estimate is `q` times the least-squares estimate `2`.
example {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    dropoutEstimate (Matrix.of fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ)) ![1, 3] q 0 = 2 * q := by
  rw [dropout_one_feature hq0 hq1 _ _ ⟨0, by simp⟩]
  simp [Fin.sum_univ_two]
  ring

-- Ridge regression changes its fit with the scale of the feature; dropout does not.
example : !![(1 : ℝ)] *ᵥ LeastSquares.ridgeEstimate !![(1 : ℝ)] ![1] 1 = ![1 / 2] ∧
    !![(2 : ℝ)] *ᵥ LeastSquares.ridgeEstimate !![(2 : ℝ)] ![1] 1 = ![4 / 5] ∧
    !![(1 : ℝ)] *ᵥ dropoutEstimate !![(1 : ℝ)] ![1] (1 / 2) = ![1 / 2] ∧
    !![(2 : ℝ)] *ᵥ dropoutEstimate !![(2 : ℝ)] ![1] (1 / 2) = ![1 / 2] :=
  ridge_fit_changes_with_scale (by norm_num) (by norm_num)

end Cslib.MachineLearning.DropoutRidge
