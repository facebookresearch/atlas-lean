/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.Boundedness

set_option autoImplicit false

/-!
# Boundedness of asynchronous stochastic-approximation iterates

Tsitsiklis (1994), Theorem 1 (p. 189), with the iterates assumed adapted to the history, the
noise envelope `A + B * ‖fun s : Fin (t + 1) => x s ω‖ ^ 2` and the growth bound stated with the
product norm of `fun i => y i / v i`: the iterates of the asynchronous update are bounded almost
surely.

The proof rewrites the envelope with `runMax_one_eq_norm` (the norm is the unit-weight running
maximum `runMax (fun _ => 1) (fun s => x s ω) t`) and the growth bound with
`weightedMaxNorm_eq_norm_div` (for positive `v` the norm is `weightedMaxNorm v y`), and then
applies `ae_bounded_of_stronglyAdapted`, Theorem 1 for adapted iterates (the end of the proof of
Theorem 1, p. 192). That theorem assumes neither Assumption 1, nor measurable read times, nor
`0 ≤ D`, so these three hypotheses are not used.

## References

* [J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*
  (Theorem 1, p. 189, and its proof, pp. 190–192)][tsitsiklis1994asynchronous]
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.Boundedness

namespace WantedExt.ComputerScience

-- `ae_bounded_of_stronglyAdapted` is the general version, without the three unused hypotheses.
set_option linter.unusedVariables false in
/-- Tsitsiklis's almost-sure boundedness theorem for asynchronous stochastic approximation
in `ℝⁿ`, under Assumptions 1–3 and 6. The filtration represents the history: the iterates
and step sizes are adapted, the read times are measurable at the current time, and the noise
is measurable at the next time. Steps lie in `[0, 1]`, their sums diverge, reads are nonfuture
and eventually refreshed, and the squared-step sums have a deterministic bound. The deterministic
noise constants are nonnegative. Conditional centering means that given the current history, the
positive and negative parts of the noise have equal conditional expectations.

The product norm of `fun i => y i / v i` is `maxᵢ |y i| / v i` for positive `v`.
The product norm of `fun s : Fin (t + 1) => x s ω` is the running unweighted coordinate
maximum through time `t`. The bound in the conclusion may depend on the sample path.

The proof does not use three of the hypotheses: Assumption 1, which the source's proof of
Theorem 1 does not use either (Section 4, pp. 190–192); the measurability of the read times,
which is not needed once the iterates are assumed adapted; and $D \ge 0$, which follows from the
growth bound at $y = 0$.

Source: [J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*
(Assumptions 1–3 and 6, pp. 188–189, and Theorem 1, p. 189)][tsitsiklis1994asynchronous]. -/
@[nolint unusedArguments]
public theorem ae_bounded_asynchronous_stochasticApproximation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (n : ℕ)
    (F : (Fin n → ℝ) → Fin n → ℝ)
    (α w : Fin n → ℕ → Ω → ℝ)
    (τ : Fin n → Fin n → ℕ → Ω → ℕ)
    (x : ℕ → Ω → Fin n → ℝ)
    (A B : ℝ≥0) (C : ℝ)
    (hx : ∀ t ω i, x (t + 1) ω i = x t ω i + α i t ω *
      (F (fun j => x (τ i j t ω) ω j) i - x t ω i + w i t ω))
    (hτ_le : ∀ i j t ω, τ i j t ω ≤ t)
    (hτ_refresh : ∀ᵐ ω ∂μ, ∀ i j, Tendsto (fun t => τ i j t ω) atTop atTop)
    (hx_history : StronglyAdapted ℱ x)
    (hα_history : ∀ i, StronglyAdapted ℱ (α i))
    (hτ_history : ∀ i j t, Measurable[ℱ t] (τ i j t))
    (hw_history : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i,
      Tendsto (fun k => ∑ t ∈ Finset.range k, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i k, ∑ t ∈ Finset.range k, α i t ω ^ 2 ≤ C)
    (hw_centered : ∀ i t,
      μ⁻[fun ω => ENNReal.ofReal (w i t ω) | ℱ t] =ᵐ[μ]
        μ⁻[fun ω => ENNReal.ofReal (-w i t ω) | ℱ t])
    (hw_secondMoment : ∀ i t,
      μ⁻[fun ω => ENNReal.ofReal (w i t ω ^ 2) | ℱ t] ≤ᵐ[μ]
        fun ω => ENNReal.ofReal ((A : ℝ) + (B : ℝ) *
          ‖fun s : Fin (t + 1) => x s ω‖ ^ 2))
    (v : Fin n → ℝ) (β D : ℝ)
    (hv : ∀ i, 0 < v i) (hβ_nonneg : 0 ≤ β) (hβ_lt_one : β < 1) (hD : 0 ≤ D)
    (hF_growth : ∀ y, ‖fun i => F y i / v i‖ ≤ β * ‖fun i => y i / v i‖ + D) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ t i, |x t ω i| ≤ K := by
  have hF : ∀ y, weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + D := fun y => by
    rw [weightedMaxNorm_eq_norm_div hv, weightedMaxNorm_eq_norm_div hv]
    exact hF_growth y
  have hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => (A : ℝ) + (B : ℝ) * runMax (fun _ => 1) (fun s => x s ω) t ^ 2 := fun i t =>
    ⟨by simpa only [runMax_one_eq_norm] using hw_secondMoment i t, hw_centered i t⟩
  exact ae_bounded_of_stronglyAdapted hx hτ_le hx_history hw_history hα_history hw hα01 hα_div
    hα_sq hv hβ_nonneg hβ_lt_one hF

end WantedExt.ComputerScience
