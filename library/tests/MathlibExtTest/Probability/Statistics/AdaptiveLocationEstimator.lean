/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.AdaptiveLocationEstimator

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MathlibExtTest.Probability.Statistics.AdaptiveLocationEstimator

-- At the standard normal law, whose density `g x = exp (-x² / 2) / √(2π)` is even, smooth and
-- has `g' x = -x g x`, so Fisher information `∫ g'² / g = ∫ x² g = 1`, the adaptive estimators
-- are measurable, equivariant and have the limit law `N(0, 1)`.
example : ∃ T : ∀ n : ℕ, (Fin n → ℝ) → ℝ, (∀ n, Measurable (T n)) ∧
    (∀ n, 0 < n → ∀ (x : Fin n → ℝ) (c : ℝ), T n (fun i => x i + c) = T n x + c) ∧
    (∀ n, 0 < n → ∀ (x : Fin n → ℝ) (a : ℝ), 0 < a → T n (fun i => a * x i) = a * T n x) ∧
    ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ =>
      ∫ x, f (Real.sqrt n * T n x) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1))
      atTop (𝓝 (∫ x, f x ∂(gaussianReal 0 1))) := by
  obtain ⟨T, hTm, hTc, hTa, hT⟩ :=
    MathlibExt.Probability.Statistics.EfficiencyWanted.exists_adaptive_location_estimator
  set g : ℝ → ℝ := gaussianPDFReal 0 1 with hg
  have hg_eq : g = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    ext x
    simp [hg, gaussianPDFReal]
  have hgpos (x : ℝ) : 0 < g x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hderiv (x : ℝ) : deriv g x = -x * g x := by
    have h : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1
      ring
    rw [hg_eq, (h.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).deriv]
    ring
  have hfisher : (fun x => deriv g x ^ 2 / g x) = fun x => x ^ 2 * g x := by
    ext x
    rw [hderiv x]
    field_simp [(hgpos x).ne']
  have hsq : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hint : Integrable (fun x => x ^ 2 * g x) := by
    have h := hsq.integrable_sq
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [hg, mul_comm]
  have hI : ∫ x, deriv g x ^ 2 / g x = 1 := by
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
    simp only [integral_id_gaussianReal, sub_zero] at hvar
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hvar
    rw [hfisher]
    simpa [hg, mul_comm] using hvar
  refine ⟨T, hTm, hTc, hTa, fun f => ?_⟩
  have hlim := hT ⟨gaussianReal 0 1, inferInstance⟩ g
    (by simp [gaussianReal_map_neg]) (fun x => (hgpos x).le)
    (by simp [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def, hg])
    (fun _ _ => ContDiffOn.absolutelyContinuousOnInterval (by rw [hg_eq]; fun_prop))
    (by rw [hfisher]; exact hint) f
  simpa [hI] using hlim

-- Edge case of the statement: on samples of size `0` no map is translation equivariant, which is
-- why its equivariance clauses are required for `0 < n` only.
example : ¬ ∃ T : (Fin 0 → ℝ) → ℝ, ∀ (x : Fin 0 → ℝ) (c : ℝ),
    T (fun i => x i + c) = T x + c := by
  rintro ⟨T, hT⟩
  have h := hT Fin.elim0 1
  have hx : (fun i : Fin 0 => (Fin.elim0 i : ℝ) + 1) = Fin.elim0 := funext fun i => i.elim0
  rw [hx] at h
  linarith

end MathlibExtTest.Probability.Statistics.AdaptiveLocationEstimator
