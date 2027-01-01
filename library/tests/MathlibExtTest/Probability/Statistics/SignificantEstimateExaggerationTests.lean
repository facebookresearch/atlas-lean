/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.SignificantEstimateExaggeration
import Mathlib.Tactic.NormNum

/-!
# Tests for the exaggeration of significant estimates

The estimate is $\delta + U$ with $U$ the identity under the standard normal law, so $s = 1$.

* With $\delta = 1/4$ and $z = 2$, a significant estimate is at least $8$ times the true effect on
  average: the integral of the absolute estimate over the significant results is at least $8\delta$
  times the probability of significance.
* With $\delta = 1/4$ and $z = 2$, the significant results have probability
  $\Phi(-7/4) + \Phi(-9/4)$, and a significant negative estimate has probability $\Phi(-9/4)$, less
  than half of it.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Probability.SignificantEstimate

open MeasureTheory ProbabilityTheory MathlibExt.Probability.SignificantEstimate

-- the identity has the standard normal law under the standard normal law
private lemma hasLaw_id : HasLaw (fun x : ℝ => x) (gaussianReal 0 1) (gaussianReal 0 1) :=
  HasLaw.id

/-- With $\delta = 1/4$, $s = 1$ and $z = 2$, the integral of the absolute estimate over the
significant results is at least $8 \delta$ times the probability of significance. -/
example : 8 * (1 / 4) * (gaussianReal 0 1).real {x : ℝ | 2 * 1 ≤ |1 / 4 + 1 * x|} ≤
    ∫ x in {x : ℝ | 2 * 1 ≤ |1 / 4 + 1 * x|}, |1 / 4 + 1 * x| ∂(gaussianReal 0 1) := by
  have h := (exaggeration hasLaw_id measurable_id (δ := 1 / 4) (s := 1) (z := 2)
    (by norm_num) (by norm_num) (by norm_num)).2
  norm_num at h ⊢
  exact h

/-- With $\delta = 1/4$, $s = 1$ and $z = 2$, the significant results have probability
$\Phi(-7/4) + \Phi(-9/4)$ and the significant negative estimates probability $\Phi(-9/4)$, less than
half of it. -/
example : (gaussianReal 0 1).real {x : ℝ | 2 * 1 ≤ |1 / 4 + 1 * x|} =
      cdf (gaussianReal 0 1) (-7 / 4) + cdf (gaussianReal 0 1) (-9 / 4) ∧
    (gaussianReal 0 1).real {x : ℝ | 2 * 1 ≤ |1 / 4 + 1 * x| ∧ 1 / 4 + 1 * x < 0} =
      cdf (gaussianReal 0 1) (-9 / 4) ∧
    2 * (gaussianReal 0 1).real {x : ℝ | 2 * 1 ≤ |1 / 4 + 1 * x| ∧ 1 / 4 + 1 * x < 0} <
      (gaussianReal 0 1).real {x : ℝ | 2 * 1 ≤ |1 / 4 + 1 * x|} := by
  obtain ⟨h1, h2⟩ := measureReal_significant hasLaw_id measurable_id (δ := 1 / 4) (s := 1)
    (z := 2) (by norm_num) (by norm_num)
  have h3 := two_mul_measureReal_wrongSign_lt hasLaw_id measurable_id (δ := 1 / 4) (s := 1)
    (z := 2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, h3⟩
  · rw [h1]; norm_num
  · rw [h2]; norm_num

end MathlibExtTest.Probability.SignificantEstimate
