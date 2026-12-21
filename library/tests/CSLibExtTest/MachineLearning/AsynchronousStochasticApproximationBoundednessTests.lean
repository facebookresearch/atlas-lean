/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.AsynchronousStochasticApproximationBoundedness

/-!
# Tests for the boundedness of asynchronous stochastic-approximation iterates

The library's counterexample model (`exists_isAsyncIteration_not_ae_bounded`) on `Fin (n + 1)`
satisfies every hypothesis of `ae_bounded_asynchronous_stochasticApproximation` except the growth
bound, with `A = B = 0` and `C = 2`, and its iterates are not almost surely bounded. Applying the
theorem to it therefore shows that its map has no positive weights, `0 ≤ β < 1` and `0 ≤ D` with
`‖fun i => F y i / v i‖ ≤ β * ‖fun i => y i / v i‖ + D` for every `y`. Any drift between the
library's hypothesis forms and those of the theorem fails to elaborate here.
-/

open MeasureTheory Filter

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.Boundedness

example {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (n : ℕ) :
    ∃ F : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ, ¬∃ (v : Fin (n + 1) → ℝ) (β D : ℝ),
      (∀ i, 0 < v i) ∧ 0 ≤ β ∧ β < 1 ∧ 0 ≤ D ∧
        ∀ y, ‖fun i => F y i / v i‖ ≤ β * ‖fun i => y i / v i‖ + D := by
  obtain ⟨F, α, w, τ, x, hx, hτ_le, hτ_refresh, hx0, hw_meas, hα_adapted, hτ_meas, hF_meas,
    hw, hα01, hα_div, hα_sq, -, -, hNotBdd⟩ :=
    exists_isAsyncIteration_not_ae_bounded (ι := Fin (n + 1)) μ ℱ
  refine ⟨F, fun ⟨v, β, D, hv, hβ, hβ1, hD, hF⟩ => hNotBdd ?_⟩
  have hx_adapted : StronglyAdapted ℱ x :=
    hx.stronglyAdapted hF_meas hx0 hα_adapted hw_meas hτ_meas hτ_le
  exact WantedExt.ComputerScience.ae_bounded_asynchronous_stochasticApproximation μ ℱ (n + 1) F
    α w τ x 0 0 2 hx hτ_le hτ_refresh hx_adapted hα_adapted hτ_meas hw_meas hα01 hα_div hα_sq
    (fun i t => (hw i t).condLExp_pos_eq_neg) (fun i t => by simpa using (hw i t).condLExp_sq_le)
    v β D hv hβ hβ1 hD hF
