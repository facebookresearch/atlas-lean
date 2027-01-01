/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.StochasticApproximation.Lyapunov
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

/-!
# Tests for stochastic approximation with a Lyapunov function

* For a contraction in the maximum norm, the iterates converge: the case of the second theorem
  with the norm itself.
* An exact instance beyond weighted maximum norms: the map
  `rot y = (4/5) R y` on `ℝ²`, with `R` the rotation of cosine `3/5` and sine `4/5`, contracts
  with factor `4/5` in the Euclidean norm (`‖rot y‖² = (16/25) ‖y‖²`), so the iterates of
  stochastic approximation converge to `0`. No maximum norm with positive weights makes it a
  contraction: for all weights `v` and every `β < 1` some vector `y` has
  `‖rot y‖_v ≥ (28/25) ‖y‖_v > β ‖y‖_v`; `28/25` is the largest eigenvalue of the matrix of the
  absolute values of the entries of `(4/5) R`.
-/

open MeasureTheory Filter Topology Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
  Cslib.MachineLearning.StochasticApproximation.ScaledIterate
  Cslib.MachineLearning.StochasticApproximation.AsyncIteration
  Cslib.MachineLearning.StochasticApproximation.Lyapunov

namespace CSLibExtTest.MachineLearning.StochasticApproximation.Lyapunov

/-- For a contraction in the maximum norm, synchronous stochastic approximation converges. -/
example {Ω ι : Type*} [Fintype ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {x w : ℕ → Ω → ι → ℝ} {α : ℕ → Ω → ℝ}
    {F : (ι → ℝ) → ι → ℝ} {xstar : ι → ℝ} {β A B C₀ : ℝ} (hβ1 : β < 1)
    (hF : ∀ y, ‖F y - xstar‖ ≤ β * ‖y - xstar‖) (hF_meas : Measurable F)
    (hx : ∀ t ω, x (t + 1) ω = x t ω + α t ω • (F (x t ω) - x t ω + w t ω))
    (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t)) (hα_adapted : StronglyAdapted ℱ α)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (fun ω => w t ω i)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ t ∈ Finset.range n, α t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ n, ∑ t ∈ Finset.range n, α t ω ^ 2 ≤ C₀) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 xstar) :=
  ae_tendsto_of_seminorm_contraction (N := normSeminorm ℝ (ι → ℝ))
    (fun z hz => by simpa using hz) hβ1 (fun y => by simpa using hF y) hF_meas hx hx0
    hw_meas hα_adapted hw hα01 hα_div hα_sq

/-! ### A contraction in the Euclidean norm only -/

/-- The map `y ↦ (4/5) R y`, with `R` the rotation of cosine `3/5` and sine `4/5`. -/
noncomputable def rot (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(12 * y 0 - 16 * y 1) / 25, (16 * y 0 + 12 * y 1) / 25]

/-- The Euclidean norm on `ℝ²`, as a seminorm. -/
noncomputable def euclid : Seminorm ℝ (Fin 2 → ℝ) :=
  (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap

theorem euclid_apply (y : Fin 2 → ℝ) : euclid y = √(y 0 ^ 2 + y 1 ^ 2) := by
  simp [euclid, EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem rot_continuous : Continuous rot := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [rot] <;> fun_prop

/-- `rot` contracts with factor `4/5` in the Euclidean norm. -/
theorem euclid_rot (y : Fin 2 → ℝ) : euclid (rot y - 0) ≤ 4 / 5 * euclid (y - 0) := by
  rw [sub_zero, sub_zero, euclid_apply, euclid_apply]
  have e : rot y 0 ^ 2 + rot y 1 ^ 2 = (4 / 5) ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by
    simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- No maximum norm with positive weights makes `rot` a contraction. -/
example (v : Fin 2 → ℝ) (hv : ∀ i, 0 < v i) (β : ℝ) (hβ : β < 1) :
    ∃ y, β * weightedMaxNorm v y < weightedMaxNorm v (rot y) := by
  have hv0 := hv 0
  have hv1 := hv 1
  rcases le_total (v 1) (v 0) with h | h
  · refine ⟨![v 0, v 1], ?_⟩
    have h1 : weightedMaxNorm v ![v 0, v 1] ≤ 1 := weightedMaxNorm_le hv zero_le_one fun i => by
      fin_cases i <;> simp [abs_of_pos hv0, abs_of_pos hv1]
    have h0 := weightedMaxNorm_nonneg hv ![v 0, v 1]
    have h2 := div_le_weightedMaxNorm v (rot ![v 0, v 1]) 1
    have h3 : 28 / 25 ≤ |rot ![v 0, v 1] 1| / v 1 := by
      rw [le_div_iff₀ hv1]
      simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [abs_of_pos (by linarith)]
      linarith
    rcases le_or_gt β 0 with hb | hb
    · nlinarith
    · nlinarith
  · refine ⟨![v 0, -v 1], ?_⟩
    have h1 : weightedMaxNorm v ![v 0, -v 1] ≤ 1 := weightedMaxNorm_le hv zero_le_one fun i => by
      fin_cases i <;> simp [abs_of_pos hv0, abs_of_pos hv1]
    have h0 := weightedMaxNorm_nonneg hv ![v 0, -v 1]
    have h2 := div_le_weightedMaxNorm v (rot ![v 0, -v 1]) 0
    have h3 : 28 / 25 ≤ |rot ![v 0, -v 1] 0| / v 0 := by
      rw [le_div_iff₀ hv0]
      simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [abs_of_pos (by linarith)]
      linarith
    rcases le_or_gt β 0 with hb | hb
    · nlinarith
    · nlinarith

/-- Stochastic approximation with the map `rot` converges to `0`. -/
example {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {x w : ℕ → Ω → Fin 2 → ℝ} {α : ℕ → Ω → ℝ} {A B C₀ : ℝ}
    (hx : ∀ t ω, x (t + 1) ω = x t ω + α t ω • (rot (x t ω) - x t ω + w t ω))
    (hx0 : StronglyMeasurable[ℱ 0] (x 0))
    (hw_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (w t)) (hα_adapted : StronglyAdapted ℱ α)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (fun ω => w t ω i)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ t ∈ Finset.range n, α t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ n, ∑ t ∈ Finset.range n, α t ω ^ 2 ≤ C₀) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 0) := by
  refine ae_tendsto_of_seminorm_contraction (N := euclid) (xstar := 0) (β := 4 / 5)
    (fun z hz => ?_) (by norm_num) euclid_rot rot_continuous.measurable hx hx0
    hw_meas hα_adapted hw hα01 hα_div hα_sq
  rw [euclid_apply] at hz
  have h := (Real.sqrt_eq_zero (by positivity)).1 hz
  have h0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have h1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  funext i
  fin_cases i
  · exact h0
  · exact h1

end CSLibExtTest.MachineLearning.StochasticApproximation.Lyapunov
