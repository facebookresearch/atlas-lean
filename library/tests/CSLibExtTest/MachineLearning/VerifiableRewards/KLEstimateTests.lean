/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.KLEstimate
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The per-token KL estimate: examples

On the two responses `true` and `false`:

* the estimate vanishes when the two distributions agree, and is `-1` by convention at a response
  that the sampling distribution does not charge;
* for the uniform distribution against `(1/4, 3/4)`, at `false` the plain estimate
  `-log (3/2)` is negative while the estimate `1/2 - log (3/2)` is positive, and the supports
  agree, so the mean of the estimate is the divergence;
* for the point mass at `true` against the uniform distribution, the mean of the estimate is the
  divergence minus `1/2`, the uniform probability of `false`, so it is strictly smaller.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.KLEstimate

open MeasureTheory InformationTheory Cslib.MachineLearning.VerifiableRewards
open scoped ENNReal

/-- The uniform distribution on `Bool`. -/
noncomputable def unif : PMF Bool :=
  PMF.ofFintype (fun _ => ENNReal.ofReal (1 / 2)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

/-- The distribution `(1/4, 3/4)` on `(true, false)`. -/
noncomputable def ref : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then 1 / 4 else 3 / 4)) (by
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

theorem unif_toReal (b : Bool) : (unif b).toReal = 1 / 2 := by
  rw [unif, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by norm_num)]

theorem ref_true : (ref true).toReal = 1 / 4 := by
  rw [ref, PMF.ofFintype_apply, ite_eq_left rfl, ENNReal.toReal_ofReal (by norm_num)]

theorem ref_false : (ref false).toReal = 3 / 4 := by
  rw [ref, PMF.ofFintype_apply, ite_eq_right Bool.false_ne_true,
    ENNReal.toReal_ofReal (by norm_num)]

theorem unif_ne_zero (b : Bool) : unif b ≠ 0 := by
  intro h
  have := unif_toReal b
  rw [h, ENNReal.toReal_zero] at this
  norm_num at this

theorem ref_ne_zero (b : Bool) : ref b ≠ 0 := by
  intro h
  cases b
  · have := ref_false
    rw [h, ENNReal.toReal_zero] at this
    norm_num at this
  · have := ref_true
    rw [h, ENNReal.toReal_zero] at this
    norm_num at this

/-- The estimate vanishes when the two distributions agree. -/
example (b : Bool) : klEstimate unif unif b = 0 :=
  (klEstimate_eq_zero_iff (unif_ne_zero b) (unif_ne_zero b)).2 rfl

/-- At a response that the sampling distribution does not charge, the estimate is `-1`, by the
conventions `x / 0 = 0` and `log 0 = 0`. -/
example : klEstimate (PMF.pure true) unif false = -1 := by
  simp [klEstimate, PMF.pure_apply]

/-- At `false`, the plain estimate `-log u = -log (3/2)` is negative while the estimate
`u - log u - 1 = 1/2 - log (3/2)` is positive. -/
example : -Real.log ((ref false).toReal / (unif false).toReal) < 0 ∧
    0 < klEstimate unif ref false := by
  have hu : (ref false).toReal / (unif false).toReal = 3 / 2 := by
    rw [ref_false, unif_toReal]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hu, neg_lt_zero]
    exact Real.log_pos (by norm_num)
  · rw [klEstimate, hu]
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num)
    linarith

/-- The uniform distribution and `(1/4, 3/4)` charge the same responses, so the mean of the
estimate under the uniform distribution is the divergence. -/
example : klDiv unif.toMeasure ref.toMeasure =
    ENNReal.ofReal (∑ b, (unif b).toReal * klEstimate unif ref b) :=
  klDiv_eq_ofReal_sum_mul_klEstimate (fun b h => absurd h (ref_ne_zero b))
    (fun b h => absurd h (unif_ne_zero b))

/-- For the point mass at `true` against the uniform distribution, the mean of the estimate is the
divergence minus `1/2`, the uniform probability of `false`. -/
example : ∑ b, ((PMF.pure true) b).toReal * klEstimate (PMF.pure true) unif b =
    (klDiv (PMF.pure true).toMeasure unif.toMeasure).toReal - 1 / 2 := by
  rw [sum_mul_klEstimate fun b h => absurd h (unif_ne_zero b)]
  have hs : {b : Bool | (PMF.pure true) b = 0} = {false} := by
    ext b
    cases b <;> simp [PMF.pure_apply]
  rw [hs, PMF.toOuterMeasure_apply_singleton, unif_toReal]

/-- For the point mass at `true` against the uniform distribution, the mean of the estimate is
strictly smaller than the divergence, as the uniform distribution charges `false`. -/
example : ∑ b, ((PMF.pure true) b).toReal * klEstimate (PMF.pure true) unif b <
    (klDiv (PMF.pure true).toMeasure unif.toMeasure).toReal := by
  have h := sum_mul_klEstimate_le (π := PMF.pure true) (πref := unif)
    fun b h => absurd h (unif_ne_zero b)
  refine lt_of_le_of_ne h.1 fun heq => ?_
  have := h.2.1 heq false (by simp [PMF.pure_apply])
  exact unif_ne_zero false this

end CSLibExtTest.MachineLearning.VerifiableRewards.KLEstimate
