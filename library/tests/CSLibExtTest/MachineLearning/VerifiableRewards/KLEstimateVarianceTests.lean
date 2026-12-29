/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.KLEstimateVariance
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Tests for the variance of two estimates of a KL divergence

* Two answers, the old law `(1/2, 1/2)` and the new law `(11/20, 9/20)`: the divergence is
  `-log(99/100)/2`, the variance of `-log r` is `(log(11/9)/2)²` and that of `r - 1 - log r` is
  `(log(11/9)/2 - 1/10)²`.
* Equal laws: both estimates have variance `0`.
* The new law `(19/20, 1/20)`, with `|r - 1| ≤ 9/10`: the bounds with `c = 9/10`.

Every hypothesis of the statements is proved.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.KLEstimateVariance

open MeasureTheory ProbabilityTheory InformationTheory Cslib.MachineLearning.VerifiableRewards
open Cslib.MachineLearning.VerifiableRewards.KLEstimateVariance
open scoped ENNReal

/-- **The uniform law on two answers.** The law that gives the probability $1/2$ to each of the
two answers true and false. -/
noncomputable def half : PMF Bool :=
  PMF.ofFintype (fun _ => 1 / 2) (by rw [Fintype.sum_bool]; exact ENNReal.add_halves 1)

/-- **A tilted law on two answers.** For a real number $x$ with $|x| < 1$, the law that gives the
probability $(1 + x)/2$ to the answer true and $(1 - x)/2$ to the answer false. -/
noncomputable def tilted (x : ℝ) (hx : |x| < 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then (1 + x) / 2 else (1 - x) / 2)) (by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      show (1 + x) / 2 + (1 - x) / 2 = 1 by ring, ENNReal.ofReal_one])

/-- **The law at $x = 1/10$.** For the old law $q = (1/2, 1/2)$ and the new law
$p = (11/20, 9/20)$ on two answers, the divergence
$\mathrm{KL}(q \,\|\, p) = \sum_y q(y)\log(q(y)/p(y))$ is $-\log(99/100)/2$, the variance of
$-\log r$ under $q$ is $(\log(11/9)/2)^2$ and that of $r - 1 - \log r$ is
$(\log(11/9)/2 - 1/10)^2$, where $r = p/q$ is the ratio of the new to the old probability. -/
theorem one_tenth :
    (klDiv half.toMeasure (tilted (1 / 10) (by norm_num [abs_of_pos])).toMeasure).toReal =
        -(Real.log (99 / 100) / 2) ∧
      Var[fun y => -Real.log (ratio half (tilted (1 / 10) (by norm_num [abs_of_pos])) y);
        half.toMeasure] = (Real.log (11 / 9) / 2) ^ 2 ∧
      Var[klEstimate half (tilted (1 / 10) (by norm_num [abs_of_pos])); half.toMeasure] =
        (Real.log (11 / 9) / 2 - 1 / 10) ^ 2 := by
  have h := two_answers (x := 1 / 10) (q := half) (p := tilted (1 / 10) (by norm_num [abs_of_pos]))
    (by norm_num [abs_of_pos]) (fun b => by simp [half])
    (by simp [tilted]) (by simp [tilted])
  norm_num at h
  norm_num
  exact h

/-- **Equal laws.** For a law $q$ on a finite set of answers that charges every answer, both
estimates $-\log r$ and $r - 1 - \log r$ with the new law equal to $q$ have variance $0$ under $q$:
here $r = 1$. -/
theorem same_law {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (q : PMF Y) (hq : ∀ y, q y ≠ 0) :
    Var[fun y => -Real.log (ratio q q y); q.toMeasure] = 0 ∧
      Var[klEstimate q q; q.toMeasure] = 0 := by
  have hr : ∀ y, ratio q q y = 1 := fun y =>
    div_self (ENNReal.toReal_pos (hq y) (q.apply_ne_top y)).ne'
  have hA : (fun y => -Real.log (ratio q q y)) = 0 := by
    funext y; simp [hr y]
  have hB : klEstimate q q = 0 := by
    funext y
    have := (same_mean hq hq).1 y
    simp [this, hr y]
  rw [hA, hB]
  exact ⟨variance_zero _, variance_zero _⟩

-- The ratio of the law tilted by `9/10` to the uniform law.
private theorem ratio_nine_tenths (b : Bool) :
    ratio half (tilted (9 / 10) (by norm_num [abs_of_pos])) b = if b then 19 / 10 else 1 / 10 := by
  cases b <;> simp [ratio, half, tilted] <;> norm_num

/-- **A ratio far from $1$.** For the old law $q = (1/2, 1/2)$ and the new law $p = (19/20, 1/20)$
on two answers, the ratio $r = p/q$ satisfies $|r - 1| \le 9/10$, and with
$c = 9/10$ the bounds read $(20/361)\,\mathrm{KL} - \mathrm{KL}^2 \le \mathrm{Var}(-\log r)$ and
$\mathrm{Var}(r - 1 - \log r) \le E (r - 1 - \log r)^2 \le (81/20)\,\mathrm{KL}$, where
$\mathrm{KL} = \sum_y q(y)\log(q(y)/p(y))$. -/
theorem nine_tenths :
    (∀ y, |ratio half (tilted (9 / 10) (by norm_num [abs_of_pos])) y - 1| ≤ 9 / 10) ∧
      20 / 361 * (klDiv half.toMeasure
          (tilted (9 / 10) (by norm_num [abs_of_pos])).toMeasure).toReal -
          (klDiv half.toMeasure (tilted (9 / 10) (by norm_num [abs_of_pos])).toMeasure).toReal ^ 2
        ≤ Var[fun y => -Real.log (ratio half (tilted (9 / 10) (by norm_num [abs_of_pos])) y);
          half.toMeasure] ∧
      Var[klEstimate half (tilted (9 / 10) (by norm_num [abs_of_pos])); half.toMeasure] ≤
        ∫ y, klEstimate half (tilted (9 / 10) (by norm_num [abs_of_pos])) y ^ 2
          ∂half.toMeasure ∧
      ∫ y, klEstimate half (tilted (9 / 10) (by norm_num [abs_of_pos])) y ^ 2 ∂half.toMeasure ≤
        81 / 20 * (klDiv half.toMeasure
          (tilted (9 / 10) (by norm_num [abs_of_pos])).toMeasure).toReal := by
  have hr : ∀ y, |ratio half (tilted (9 / 10) (by norm_num [abs_of_pos])) y - 1| ≤ 9 / 10 :=
    fun y => by
      rw [ratio_nine_tenths]
      cases y <;> norm_num [abs_of_pos, abs_of_neg]
  obtain ⟨h1, h2, h3⟩ := variance_bounds (by norm_num) hr
  norm_num at h1 h3
  exact ⟨hr, by linarith, h2, h3⟩

end CSLibExtTest.MachineLearning.VerifiableRewards.KLEstimateVariance
