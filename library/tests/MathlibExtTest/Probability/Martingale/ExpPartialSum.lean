/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.ExpPartialSum

/-!
# Tests for exponential submartingales of independent sums
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExtTest.Probability.Martingale.ExpPartialSum

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/- The exponential partial-sum process of independent variables is a submartingale, and Doob's
inequality bounds the probability that its running maximum reaches `ε` by `∫ M_n / ε`. -/
example {W : ℕ → Ω → ℝ} (hWsm : ∀ j, StronglyMeasurable (W j)) (hWindep : iIndepFun W μ)
    {t : ℝ} (hint : ∀ i, Integrable (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range (i + 1), W j ω)) μ)
    (hlower : ∀ j, 1 ≤ ∫ ω, Real.exp (t * W j ω) ∂μ) {ε : ℝ≥0} (hε : ε ≠ 0) (n : ℕ) :
    μ {ω | (ε : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
        Real.exp (t * ∑ j ∈ Finset.range (k + 1), W j ω)} ≤
      ENNReal.ofReal (∫ ω, Real.exp (t * ∑ j ∈ Finset.range (n + 1), W j ω) ∂μ) / ε :=
  (submartingale_exp_mul_sum_of_iIndepFun hWsm hWindep hint hlower).measure_le_sup'_le
    (fun _ _ ↦ (Real.exp_pos _).le) hε n le_rfl

/- Doob's inequality for the constant submartingale `1`: the running maximum reaches `1`
with probability at most `1`. -/
example (𝒢 : Filtration ℕ ‹MeasurableSpace Ω›) (n : ℕ) :
    μ {_ω | ((1 : ℝ≥0) : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun _ ↦ (1 : ℝ)} ≤ ENNReal.ofReal 1 / (1 : ℝ≥0) :=
  (martingale_const 𝒢 μ (1 : ℝ)).submartingale.measure_le_sup'_le (fun _ _ ↦ zero_le_one)
    one_ne_zero n (by simp)

end MathlibExtTest.Probability.Martingale.ExpPartialSum
