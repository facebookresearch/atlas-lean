/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.RecursiveLeastSquaresRlsErrorSqLeLogDivLambdaMin

open MeasureTheory Filter Matrix
open MathlibExt.Analysis.Control.RecursiveLeastSquares
open MathlibExt.Analysis.Control.RecursiveLeastSquaresWanted

/-- With unit scalar regressors and unit initial covariance, the information after
`t + 1` observations is `t + 2`. The squared error thus decays at rate `log(t + 2) / (t + 2)`. -/
example {Ω : Type*} {m₀ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) (θ θ₀ : Fin 1 → ℝ) (w : ℕ → Ω → ℝ) (hw : Adapted ℱ w)
    {β : ℝ} (hβ : 2 < β) (hint : ∀ k, Integrable (fun ω => |w (k + 1) ω| ^ β) μ)
    (hmart : ∀ k, μ[w (k + 1) | ℱ k] =ᵐ[μ] 0)
    (hmom : ∃ C : Ω → ℝ, ∀ k, μ[fun ω => |w (k + 1) ω| ^ β | ℱ k] ≤ᵐ[μ] C) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ᶠ t : ℕ in atTop,
      ((rls (fun _ _ => 1) (fun k => θ 0 + w k ω) θ₀ 1 (t + 1)).1 0 - θ 0) ^ 2 ≤
        C * Real.log (t + 2) / (t + 2) := by
  have h := rls_error_sq_le_log_div_lambdaMin μ ℱ θ (fun _ _ _ => 1) w
    (fun k ω => θ 0 + w k ω) (fun _ => measurable_const) hw hβ hint hmart hmom
    (fun _ _ => by simp [dotProduct]) θ₀ PosDef.one
  filter_upwards [h] with ω hω
  obtain ⟨C, hC⟩ := hω (by
    simp [dotProduct]
    exact tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop)
  refine ⟨C, ?_⟩
  filter_upwards [hC] with t ht
  have hbound := ht (t + 2) (fun x => by
    simp only [rlsInformation, dotProduct, mulVec, Matrix.add_apply, Matrix.sum_apply,
      vecMulVec_apply]
    simp
    exact le_of_eq (by ring))
  rw [le_div_iff₀ (by positivity), mul_comm]
  simpa [dotProduct, sq, show 1 + ((t : ℝ) + 1) = t + 2 by ring] using hbound
