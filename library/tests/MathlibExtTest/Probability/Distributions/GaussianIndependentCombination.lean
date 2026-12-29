/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianIndependentCombination

/-! # Linear combinations of independent Gaussians with unequal means and variances -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExtTest.Probability.Distributions.GaussianIndependentCombination

/-- Under the product of `𝓝(1, 1)` and `𝓝(0, 4)`, the combination `z 0 - 2 * z 1` has mean
`1 * 1 - 2 * 0 = 1` and variance `1 ^ 2 * 1 + 2 ^ 2 * 4 = 17`: the variances add with the squared
weights, whatever the signs of the weights. -/
public theorem difference_law :
    HasLaw (fun z : Fin 2 → ℝ => z 0 - 2 * z 1) (gaussianReal 1 17)
      (Measure.pi fun i : Fin 2 => gaussianReal (![1, 0] i) (![1, 4] i)) := by
  set μ : Fin 2 → Measure ℝ := fun i => gaussianReal (![1, 0] i) (![1, 4] i)
  have hind : iIndepFun (fun (i : Fin 2) (z : Fin 2 → ℝ) => z i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ t => t) fun _ => aemeasurable_id
  have hX (i : Fin 2) : HasLaw (fun z : Fin 2 → ℝ => z i)
      (gaussianReal (![1, 0] i) (![1, 4] i)) (Measure.pi μ) :=
    (measurePreserving_eval μ i).hasLaw
  have h := hind.hasLaw_sum_mul_gaussianReal hX ![1, -2]
  have hm : (∑ i : Fin 2, (![1, -2] i : ℝ) * ![1, 0] i) = 1 := by
    norm_num [Fin.sum_univ_two]
  have hv : (∑ i : Fin 2, NNReal.mk ((![1, -2] i : ℝ) ^ 2) (sq_nonneg _) * ![1, 4] i) = 17 := by
    apply NNReal.eq
    rw [NNReal.coe_sum]
    norm_num [Fin.sum_univ_two]
  have hf : (fun z : Fin 2 → ℝ => ∑ i, (![1, -2] i : ℝ) * z i) =
      fun z : Fin 2 → ℝ => z 0 - 2 * z 1 := by
    funext z
    simp [Fin.sum_univ_two]
    ring
  rw [hm, hv, hf] at h
  exact h

end MathlibExtTest.Probability.Distributions.GaussianIndependentCombination
