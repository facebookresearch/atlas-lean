/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.LaplaceUniformMixture

/-! # Tests for `ProbabilityTheory.laplace_uniform_mixture_kurtosis_tail_risk`

With `σ = 1` the mixture puts weight `p` on the Laplace law with scale `1/√2` and weight `1 - p`
on the uniform law on `[-√3, √3]`.

* With `p = 1/10` the excess kurtosis is `(9/10)(-6/5) + 3/10 = -39/50 < 0`, below that of the
  normal law, while the tail ratio still tends to `0` and every left-tail probability is
  positive.
* With `p = 1/2` the excess kurtosis is `9/10`.
* The identity on the mixture law itself satisfies the hypothesis, so the conclusions hold for
  a concrete random variable.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace MathlibExtTest.Probability.Distributions.LaplaceUniformMixture

/-- With weight `1/10` on the Laplace law, the excess kurtosis is `-39/50`, which is negative. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → ℝ}
    (hy : HasLaw y (ENNReal.ofReal (1 / 10) • laplaceMeasure 0 (1 / √2) +
      ENNReal.ofReal (1 - 1 / 10) • volume[|Icc (-(√3 * 1)) (√3 * 1)]) μ) :
    (∫ ω, y ω ^ 4 ∂μ) / (∫ ω, y ω ^ 2 ∂μ) ^ 2 - 3 = -39 / 50 ∧
      (∫ ω, y ω ^ 4 ∂μ) / (∫ ω, y ω ^ 2 ∂μ) ^ 2 - 3 < 0 := by
  have h := laplace_uniform_mixture_kurtosis_tail_risk one_pos ⟨by norm_num, by norm_num⟩ hy
  exact ⟨h.2.1.2.2.1.trans (by norm_num), h.2.1.2.2.2.2 (by norm_num)⟩

/-- With weight `1/10` on the Laplace law, `y` still exhibits tail risks, and its left-tail
probabilities are positive. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → ℝ}
    (hy : HasLaw y (ENNReal.ofReal (1 / 10) • laplaceMeasure 0 (1 / √2) +
      ENNReal.ofReal (1 - 1 / 10) • volume[|Icc (-(√3 * 1)) (√3 * 1)]) μ) :
    0 < μ.real {ω | y ω < -(5 * 1)} ∧
      Tendsto (fun τ => Real.log (μ.real {ω | y ω < -(τ * 1)}) /
        Real.log (cdf (gaussianReal 0 1) (-τ))) atTop (𝓝 0) := by
  have h := laplace_uniform_mixture_kurtosis_tail_risk one_pos ⟨by norm_num, by norm_num⟩ hy
  exact ⟨h.2.2.2.2.2.1 5 (by norm_num), h.2.2.2.2.2.2⟩

/-- With weight `1/2` on the Laplace law, the excess kurtosis is `9/10`. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → ℝ}
    (hy : HasLaw y (ENNReal.ofReal (1 / 2) • laplaceMeasure 0 (1 / √2) +
      ENNReal.ofReal (1 - 1 / 2) • volume[|Icc (-(√3 * 1)) (√3 * 1)]) μ) :
    (∫ ω, y ω ^ 4 ∂μ) / (∫ ω, y ω ^ 2 ∂μ) ^ 2 - 3 = 9 / 10 :=
  (laplace_uniform_mixture_kurtosis_tail_risk one_pos ⟨by norm_num, by norm_num⟩ hy).2.1.2.2.1.trans
    (by norm_num)

/-- The identity on the mixture law has that law, so the theorem applies to it: it has mean `0`
and standard deviation `1`. -/
example :
    ∫ x, id x ∂(ENNReal.ofReal (1 / 10) • laplaceMeasure 0 (1 / √2) +
        ENNReal.ofReal (1 - 1 / 10) • volume[|Icc (-(√3 * 1)) (√3 * 1)]) = 0 ∧
      √(variance id (ENNReal.ofReal (1 / 10) • laplaceMeasure 0 (1 / √2) +
        ENNReal.ofReal (1 - 1 / 10) • volume[|Icc (-(√3 * 1)) (√3 * 1)])) = 1 := by
  have h := laplace_uniform_mixture_kurtosis_tail_risk (σ := 1) (p := 1 / 10) one_pos
    ⟨by norm_num, by norm_num⟩ HasLaw.id
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

end MathlibExtTest.Probability.Distributions.LaplaceUniformMixture
