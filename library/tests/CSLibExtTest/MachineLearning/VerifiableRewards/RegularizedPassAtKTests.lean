/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.RegularizedPassAtK
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the KL-regularized pass@k optimum

* For one attempt the best policy has the success $q_1 = r e^{1/\beta}/(r e^{1/\beta} + 1 - r)$.
* With $r = 1/5$ and $\beta = 1/2$, the best success for two attempts is below $e^2/(e^2 + 4)$.

The first example assumes a reference law with positive weights, $\beta > 0$ and $0 < r < 1$; the
second assumes that $p \in (0, 1)$ solves the equation of the best success for two attempts.
-/

namespace CSLibExtTest.RegularizedPassAtK

open Real Finset Cslib.MachineLearning.VerifiableRewards.RegularizedPassAtK
open MathlibExt.Probability.FiniteDist

/-- For one attempt the best policy has the success $q_1 = r e^{1/\beta}/(r e^{1/\beta} + 1 - r)$
of the pass@1 optimum. -/
example {Y : Type*} [Fintype Y] [DecidableEq Y] {β r : ℝ} (hβ : 0 < β) {C : Finset Y}
    {πref : Y → ℝ} (hpos : ∀ y, 0 < πref y) (hsum : ∑ y, πref y = 1)
    (hr : ∑ y ∈ C, πref y = r) (hr0 : 0 < r) (hr1 : r < 1) :
    IsGreatest (passAtKObjective 1 C πref β '' {δ | IsDist δ})
      (passAtKObjective 1 C πref β fun y ↦
        if y ∈ C then r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r)) * πref y / r
        else (1 - r * exp β⁻¹ / (r * exp β⁻¹ + (1 - r))) * πref y / (1 - r)) :=
  (isGreatest_passAtKObjective hβ hpos hsum hr hr0 hr1 (root_one hβ hr0 hr1).1
    (root_one hβ hr0 hr1).2).2.2.1

/-- With $r = 1/5$ and $\beta = 1/2$, the best success for two attempts is below the best success
$e^2/(e^2 + 4)$ for one attempt. -/
example {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hroot : ((2 : ℕ) : ℝ) * (1 - p) ^ (2 - 1) =
      1 / 2 * (log (p / (1 - p)) - log (1 / 5 / (1 - 1 / 5)))) :
    p < exp 2 / (exp 2 + 4) := by
  have h := (root_lt_iff (k := 2) (β := 1 / 2) (r := 1 / 5) (by norm_num) (by norm_num)
    (by norm_num) hp hroot).1
  have hinv : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  have he : exp 2 / (exp 2 + 4) = 1 / 5 * exp (1 / 2 : ℝ)⁻¹ / (1 / 5 * exp (1 / 2 : ℝ)⁻¹ +
      (1 - 1 / 5)) := by
    rw [hinv]; field_simp; ring
  rw [he]
  refine h.mpr ?_
  rw [hinv]
  have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  have h1 := exp_one_gt_d9
  have hpos : 0 < 1 / 5 * exp 2 + (1 - 1 / 5) := by positivity
  rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, one_sub_div hpos.ne']
  push_cast
  rw [← mul_div_assoc, div_lt_one hpos]
  nlinarith

end CSLibExtTest.RegularizedPassAtK
