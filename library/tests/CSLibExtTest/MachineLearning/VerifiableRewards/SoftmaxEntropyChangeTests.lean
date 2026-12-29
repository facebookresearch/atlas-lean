/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.SoftmaxEntropyChange
import Mathlib.Tactic

/-!
# Tests for the entropy change of softmax policies

Two responses, of which only the second is correct (the binary verifiable reward $r = (0, 1)$):

* at the logits $(0, \log 3)$, so $\pi = (1/4, 3/4)$ and $J = 3/4$, the exact policy gradient is
  $(-\tfrac{3}{16}, \tfrac{3}{16})$ and lowers the entropy at the rate $-\tfrac{9}{128} \log 3$,
  and the natural policy gradient lowers it at the rate $-\tfrac{3}{16} \log 3$, for every baseline;
* at uniform logits both rates are $0$.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.SoftmaxEntropyChange

open Real Finset Cslib.MachineLearning.VerifiableRewards

private noncomputable def z2 : Fin 2 → ℝ := ![0, log 3]

private def r2 : Fin 2 → ℝ := ![0, 1]

private theorem softmax_z2_zero : softmax z2 0 = 1 / 4 := by
  simp [softmax, z2, Fin.sum_univ_two, exp_log]
  norm_num

private theorem softmax_z2_one : softmax z2 1 = 3 / 4 := by
  simp [softmax, z2, Fin.sum_univ_two, exp_log]
  norm_num

private theorem r2_zero : r2 0 = 0 := rfl

private theorem r2_one : r2 1 = 1 := rfl

private theorem expectedReward : r2 ⬝ᵥ softmax z2 = 3 / 4 := by
  simp [dotProduct, Fin.sum_univ_two, softmax_z2_one, r2_zero, r2_one]

private theorem log_three_quarters : log (3 / 4) = log 3 - log 4 :=
  log_div (by norm_num) (by norm_num)

private theorem log_quarter : log (1 / 4) = -log 4 := by
  rw [one_div, log_inv]

/-! ### The exact policy gradient -/

-- The policy gradient direction `π ⊙ (r - J)` is `(-3/16, 3/16)`.
example : (fun y => softmax z2 y * (r2 y - r2 ⬝ᵥ softmax z2)) = ![-(3 / 16), 3 / 16] := by
  ext y
  rw [expectedReward]
  fin_cases y <;> simp [softmax_z2_zero, softmax_z2_one, r2_zero, r2_one] <;> norm_num

-- Along it, the entropy decreases at the rate `9/128 · log 3`.
example : -(∑ y, softmax z2 y * log (softmax z2 y) * (softmax z2 y * (r2 y - r2 ⬝ᵥ softmax z2)) -
      (∑ y, softmax z2 y * log (softmax z2 y)) *
        ∑ y, softmax z2 y * (softmax z2 y * (r2 y - r2 ⬝ᵥ softmax z2))) =
    -(9 / 128 * log 3) := by
  rw [expectedReward]
  simp only [Fin.sum_univ_two, softmax_z2_zero, softmax_z2_one, log_three_quarters, log_quarter,
    r2_zero, r2_one]
  ring

example : HasDerivAt (fun t : ℝ => ∑ y, negMulLog (softmax (z2 + t • ![-(3 / 16), 3 / 16]) y))
    (-(9 / 128 * log 3)) 0 := by
  have hg : (fun y => softmax z2 y * (r2 y - r2 ⬝ᵥ softmax z2)) = ![-(3 / 16), 3 / 16] := by
    ext y
    rw [expectedReward]
    fin_cases y <;> simp [softmax_z2_zero, softmax_z2_one, r2_zero, r2_one] <;> norm_num
  have h := (entropy_softmax_policyGradient z2 r2).2
  rw [hg] at h
  convert h using 1
  rw [expectedReward]
  simp only [Fin.sum_univ_two, softmax_z2_zero, softmax_z2_one, log_three_quarters, log_quarter,
    r2_zero, r2_one]
  ring

/-! ### The natural policy gradient -/

-- With any baseline `c`, the entropy decreases at the rate `3/16 · log 3`.
example (c : ℝ) : HasDerivAt (fun t : ℝ => ∑ y, negMulLog (softmax (z2 + t • fun y => r2 y - c) y))
    (-(3 / 16 * log 3)) 0 := by
  convert (entropy_softmax_naturalPolicyGradient z2 r2 c).2 using 1
  simp only [Fin.sum_univ_two, softmax_z2_zero, softmax_z2_one, log_three_quarters, log_quarter,
    r2_zero, r2_one]
  ring

-- The natural-gradient direction solves `F g = ∇J`: at the second response, `3/16`.
example (c : ℝ) : ∑ y', ((if (1 : Fin 2) = y' then softmax z2 1 else 0) -
      softmax z2 1 * softmax z2 y') * (r2 y' - c) = 3 / 16 := by
  rw [(entropy_softmax_naturalPolicyGradient z2 r2 c).1 1, expectedReward, softmax_z2_one, r2_one]
  norm_num

/-! ### Uniform logits -/

private theorem softmax_zero2 (y : Fin 2) : softmax (0 : Fin 2 → ℝ) y = 1 / 2 := by
  simp [softmax]

-- At uniform logits, the natural policy gradient leaves the entropy stationary.
example (c : ℝ) : HasDerivAt
    (fun t : ℝ => ∑ y, negMulLog (softmax ((0 : Fin 2 → ℝ) + t • fun y => r2 y - c) y)) 0 0 := by
  convert (entropy_softmax_naturalPolicyGradient 0 r2 c).2 using 1
  simp only [Fin.sum_univ_two, softmax_zero2]
  ring

end CSLibExtTest.MachineLearning.VerifiableRewards.SoftmaxEntropyChange
