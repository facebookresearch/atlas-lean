/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StringTheory.NambuGotoPolyakov
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Tests of the Nambu–Goto and Polyakov actions

The identity map of $\mathbb R^2$ into $\mathbb R^{1,1}$ has induced metric
$\eta = \mathrm{diag}(-1, 1)$ and Nambu–Goto density $-T$. Its Polyakov density with the metric
$\eta$ is $-T$, with the metric $e^{2w}\eta$ (for any $w$) also $-T$, and with the metric
$-\gamma$ it is $T$. The stress tensor of the metric $e^{2w}\eta$ vanishes. For every $c$, the map
$\sigma \mapsto \eta\sigma + c$ has induced metric $\eta$. The Polyakov density with the zero
metric is $0$.
-/

public section

namespace PhyslibExtTest.StringTheory

open PhyslibExt.StringTheory Matrix
open MathlibExt.Hyperbolic (lorentzSignature)

/-- The identity map from worldsheet coordinates to $\mathbb R^{1,1}$ has partial derivatives
$\partial_a X = e_a$. -/
theorem worldsheetPartial_id (a : Fin 2) (σ : Fin 2 → ℝ) :
    worldsheetPartial (d := 1) (fun σ : Fin 2 → ℝ => σ) a σ = Pi.single a 1 := by
  rw [worldsheetPartial_def, fderiv_fun_id]
  rfl

/-- The induced metric of the identity map into $\mathbb R^{1,1}$ is $\mathrm{diag}(-1, 1)$. -/
theorem inducedMetric_id (σ : Fin 2 → ℝ) :
    inducedMetric (d := 1) (fun σ : Fin 2 → ℝ => σ) σ = lorentzSignature 1 := by
  ext a b
  rw [inducedMetric_apply, worldsheetPartial_id, worldsheetPartial_id]
  fin_cases a <;> fin_cases b <;>
    simp [lorentzSignature, dotProduct, mulVec, Fin.sum_univ_two]

/-- The determinant of $\mathrm{diag}(-1, 1)$ is $-1$. -/
theorem lorentzSignature_one_det : (lorentzSignature 1).det = -1 := by
  simp [lorentzSignature, det_diagonal, Fin.prod_univ_succ]

/-- The Nambu–Goto density of the identity map into $\mathbb R^{1,1}$ is $-T$. -/
example (T : ℝ) (σ : Fin 2 → ℝ) :
    nambuGotoDensity (d := 1) T (fun σ : Fin 2 → ℝ => σ) σ = -T := by
  rw [nambuGotoDensity_def, inducedMetric_id, lorentzSignature_one_det]
  norm_num

/-- The Polyakov density of the identity map into $\mathbb R^{1,1}$ with the metric
$\mathrm{diag}(-1, 1)$ is $-T$. -/
theorem polyakovDensity_id (T : ℝ) (σ : Fin 2 → ℝ) :
    polyakovDensity (d := 1) T (fun σ : Fin 2 → ℝ => σ) (fun _ => lorentzSignature 1) σ = -T := by
  have hs : (lorentzSignature 1).IsSymm := by simp [IsSymm, lorentzSignature]
  have hd : (lorentzSignature 1).det ≠ 0 := by rw [lorentzSignature_one_det]; norm_num
  rw [polyakovDensity_def, inducedMetric_id, lorentzSignature_one_det,
    metricContraction_self hs hd]
  norm_num

/-- For every $w$, the Polyakov density of the identity map into $\mathbb R^{1,1}$ with the metric
$e^{2w}\,\mathrm{diag}(-1, 1)$ is $-T$. -/
example (T : ℝ) (w : (Fin 2 → ℝ) → ℝ) (σ : Fin 2 → ℝ) :
    polyakovDensity (d := 1) T (fun σ : Fin 2 → ℝ => σ)
      (fun σ => Real.exp (2 * w σ) • lorentzSignature 1) σ = -T := by
  rw [polyakovDensity_weyl T _ (fun _ => lorentzSignature 1) w, polyakovDensity_id]

/-- The Polyakov density of the identity map into $\mathbb R^{1,1}$ with the metric $-\gamma$ is
$T$. -/
example (T : ℝ) (σ : Fin 2 → ℝ) :
    polyakovDensity (d := 1) T (fun σ : Fin 2 → ℝ => σ)
      (fun σ => (-1 : ℝ) • inducedMetric (d := 1) (fun σ : Fin 2 → ℝ => σ) σ) σ = T := by
  rw [polyakovDensity_conformal T _ (μ := fun _ => -1) (by norm_num), nambuGotoDensity_def,
    inducedMetric_id, lorentzSignature_one_det, Real.sign_of_neg (by norm_num)]
  norm_num

/-- For every real $w$, the stress tensor of the identity map into $\mathbb R^{1,1}$ with the
metric $e^{2w}\,\mathrm{diag}(-1, 1)$ vanishes. -/
example (w : ℝ) (σ : Fin 2 → ℝ) :
    stressTensor (d := 1) (fun σ : Fin 2 → ℝ => σ)
      (fun _ => Real.exp (2 * w) • lorentzSignature 1) σ = 0 := by
  rw [stressTensor_eq_zero_iff_of_conformalGauge _ rfl, inducedMetric_id]
  simp [lorentzSignature]

/-- For every $c$, the map $\sigma \mapsto \mathrm{diag}(-1, 1)\,\sigma + c$ into $\mathbb R^{1,1}$
has induced metric $\mathrm{diag}(-1, 1)$. -/
example (c : Fin 2 → ℝ) (σ : Fin 2 → ℝ) :
    inducedMetric (d := 1) (fun σ : Fin 2 → ℝ => lorentzSignature 1 *ᵥ σ + c) σ =
      lorentzSignature 1 := by
  have hΛ : (lorentzSignature 1)ᵀ * lorentzSignature 1 * lorentzSignature 1 =
      lorentzSignature 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [lorentzSignature, Matrix.mul_apply, Fin.sum_univ_two]
  rw [inducedMetric_poincare hΛ c (X := fun σ : Fin 2 → ℝ => σ) differentiableAt_fun_id,
    inducedMetric_id]

/-- For every map $X$ into $\mathbb R^{1,d}$, the Polyakov density with the zero metric is $0$. -/
example (d : ℕ) (T : ℝ) (X : (Fin 2 → ℝ) → (Fin (d + 1) → ℝ)) (σ : Fin 2 → ℝ) :
    polyakovDensity T X (fun _ => 0) σ = 0 := by
  simp [polyakovDensity_def]

end PhyslibExtTest.StringTheory
