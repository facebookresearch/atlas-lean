/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.HermitianForms
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# The operator `d dᶜ` on complex Euclidean space

For a real function `h` on `ℂⁿ` the one-form `dᶜ h` is `- dh ∘ i`, and `ddcEuclid h` is its exterior
derivative. For functions of class `C²` it is a form of type (1,1) (`ddcEuclid_oneOne`) given by the
second derivatives of `h` (`ddcEuclid_apply`). For smooth `h` it commutes with pullback by
holomorphic maps (`ddcEuclid_comp`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex
open scoped ContDiff Topology

variable {n : ℕ}

-- Multiplication by `i` on `ℂⁿ`, as a continuous real linear map.
def mulI (n : ℕ) : En n →L[ℝ] En n :=
  (I • ContinuousLinearMap.id ℂ (En n)).restrictScalars ℝ

@[simp] private theorem mulI_apply (v : En n) : mulI n v = I • v := rfl

-- The identification of the continuous real linear functionals on `ℂⁿ` with the alternating forms
-- of degree one.
def oneForm (n : ℕ) : (En n →L[ℝ] ℝ) →L[ℝ] En n [⋀^Fin 1]→L[ℝ] ℝ :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := En n) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv : (En n →L[ℝ] ℝ) ≃L[ℝ] En n [⋀^Fin 1]→L[ℝ] ℝ)

theorem oneForm_apply (L : En n →L[ℝ] ℝ) (v : Fin 1 → En n) : oneForm n L v = L (v 0) := rfl

-- The one-form `dᶜ h = - dh ∘ i` of a real function `h` on `ℂⁿ`. It is computed with `fderiv`, so
-- it is zero at points where `h` is not differentiable.
def dcEuclid (h : En n → ℝ) (z : En n) : En n [⋀^Fin 1]→L[ℝ] ℝ :=
  oneForm n (-((fderiv ℝ h z).comp (mulI n)))

theorem dcEuclid_apply (h : En n → ℝ) (z : En n) (v : Fin 1 → En n) :
    dcEuclid h z v = - fderiv ℝ h z (I • v 0) := by
  simp [dcEuclid, oneForm_apply]

-- The two-form `d dᶜ h` of a real function `h` on `ℂⁿ`: the exterior derivative of `dcEuclid h`.
def ddcEuclid (h : En n → ℝ) (z : En n) : TwoForm n := extDeriv (dcEuclid h) z

-- The real linear map which sends a functional `L` on `ℂⁿ` to the one-form `- L ∘ i`. Its value on
-- the derivative of `h` at `z` is `dᶜ h` at `z`.
def dcHessian (n : ℕ) : (En n →L[ℝ] ℝ) →L[ℝ] En n [⋀^Fin 1]→L[ℝ] ℝ :=
  -((oneForm n).comp ((ContinuousLinearMap.compL ℝ (En n) (En n) ℝ).flip (mulI n)))

theorem dcEuclid_eq (h : En n → ℝ) : dcEuclid h = fun z ↦ dcHessian n (fderiv ℝ h z) := by
  funext z; ext v; simp [dcEuclid_apply, dcHessian, oneForm_apply]

-- The two-form attached to a continuous real bilinear form on `ℂⁿ`, for which `d dᶜ h` at `z` is
-- the form attached to the second derivative of `h` at `z`.
def formOfHessian (H : En n →L[ℝ] En n →L[ℝ] ℝ) : TwoForm n :=
  ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ (En n) ℝ ((dcHessian n).comp H)

theorem ddcEuclid_eq {h : En n → ℝ} {z : En n} (hh : ContDiffAt ℝ 2 h z) :
    ddcEuclid h z = formOfHessian (fderiv ℝ (fderiv ℝ h) z) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ h) z :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun z ↦ dcHessian n (fderiv ℝ h z)) z =
    (dcHessian n).comp (fderiv ℝ (fderiv ℝ h) z) :=
    ((dcHessian n).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  rw [ddcEuclid, dcEuclid_eq, extDeriv, h1]
  rfl

theorem ddcEuclid_apply {h : En n → ℝ} {z : En n} (hh : ContDiffAt ℝ 2 h z) (u w : En n) :
    ddcEuclid h z ![u, w] = - fderiv ℝ (fderiv ℝ h) z u (I • w) + fderiv ℝ (fderiv ℝ h) z w
      (I • u) := by
  rw [ddcEuclid_eq hh]
  change (ContinuousAlternatingMap.alternatizeUncurryFin _) _ = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  simp [dcHessian, oneForm_apply, Fin.removeNth]

theorem ddcEuclid_oneOne {h : En n → ℝ} {z : En n} (hh : ContDiffAt ℝ 2 h z) :
    OneOne (ddcEuclid h z) := by
  intro u w
  have hs := hh.isSymmSndFDerivAt (by simp)
  rw [ddcEuclid_apply hh, ddcEuclid_apply hh, I_smul_I, I_smul_I, map_neg, map_neg,
    hs.eq u (I • w), hs.eq w (I • u)]
  ring

theorem ddcEuclid_add {g h : En n → ℝ} {z : En n} (hg : ContDiffAt ℝ 2 g z)
    (hh : ContDiffAt ℝ 2 h z) :
    ddcEuclid (g + h) z = ddcEuclid g z + ddcEuclid h z := by
  have h1 : fderiv ℝ (fderiv ℝ (g + h)) z = fderiv ℝ (fderiv ℝ g) z + fderiv ℝ (fderiv ℝ h) z := by
    have : fderiv ℝ (g + h) =ᶠ[𝓝 z] fderiv ℝ g + fderiv ℝ h := by
      filter_upwards [hg.eventually (by simp), hh.eventually (by simp)] with y h1 h2
      exact fderiv_add (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
    rw [this.fderiv_eq]
    exact fderiv_add ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  have hgh : ContDiffAt ℝ 2 (g + h) z := hg.add hh
  simp only [ddcEuclid_eq hgh, ddcEuclid_eq hg, ddcEuclid_eq hh, h1, formOfHessian,
    ContinuousLinearMap.comp_add, map_add]

theorem ddcEuclid_const_smul {h : En n → ℝ} {z : En n} (c : ℝ) (hh : ContDiffAt ℝ 2 h z) :
    ddcEuclid (c • h) z = c • ddcEuclid h z := by
  have h1 : fderiv ℝ (fderiv ℝ (c • h)) z = c • fderiv ℝ (fderiv ℝ h) z := by
    have : fderiv ℝ (c • h) =ᶠ[𝓝 z] c • fderiv ℝ h := by
      filter_upwards [hh.eventually (by simp)] with y h2
      exact fderiv_const_smul (h2.differentiableAt (by norm_num)) c
    rw [this.fderiv_eq]
    exact fderiv_const_smul
      ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) c
  have hch : ContDiffAt ℝ 2 (c • h) z := contDiffAt_const.smul hh
  rw [ddcEuclid_eq hch, ddcEuclid_eq hh, h1, formOfHessian, ContinuousLinearMap.comp_smul,
    map_smul, formOfHessian]

theorem ddcEuclid_congr {g h : En n → ℝ} {z : En n} (he : g =ᶠ[𝓝 z] h) :
    ddcEuclid g z = ddcEuclid h z := by
  have h1 : dcEuclid g =ᶠ[𝓝 z] dcEuclid h := by
    filter_upwards [he.eventually_nhds] with y hy
    rw [dcEuclid, dcEuclid, Filter.EventuallyEq.fderiv_eq hy]
  exact h1.extDeriv_eq

theorem ddcEuclid_const (c : ℝ) (z : En n) : ddcEuclid (fun _ : En n ↦ c) z = 0 := by
  rw [ddcEuclid_eq contDiffAt_const]
  have : fderiv ℝ (fun _ : En n ↦ c) = fun _ ↦ 0 := by funext y; simp
  rw [this, show fderiv ℝ (fun _ : En n ↦ (0 : En n →L[ℝ] ℝ)) z = 0 by simp, formOfHessian,
    ContinuousLinearMap.comp_zero, map_zero]

theorem ddcEuclid_add_const {h : En n → ℝ} {z : En n} (hh : ContDiffAt ℝ 2 h z) (c : ℝ) :
    ddcEuclid (fun y ↦ h y + c) z = ddcEuclid h z := by
  have := ddcEuclid_add hh (contDiffAt_const (c := c))
  rw [ddcEuclid_const, add_zero] at this
  exact this

theorem ddcEuclid_comp {h : En n → ℝ} {F : En n → En n} {z : En n} (hF : ContDiffAt ℂ ∞ F z)
    (hh : ContDiffAt ℝ ∞ h (F z)) :
    ddcEuclid (h ∘ F) z = pull (fderiv ℂ F z) (ddcEuclid h (F z)) := by
  have hFR : ContDiffAt ℝ ∞ F z := hF.restrict_scalars ℝ
  have h1 : dcEuclid (h ∘ F) =ᶠ[𝓝 z] fun y ↦ (dcEuclid h (F y)).compContinuousLinearMap
    (fderiv ℝ F y) := by
    have hF1 : ContDiffAt ℂ 1 F z := hF.of_le (by simp)
    have hh1 : ContDiffAt ℝ 1 h (F z) := hh.of_le (by simp)
    filter_upwards [hF1.eventually (by simp),
      hFR.continuousAt.eventually (hh1.eventually (by simp))] with y hy hy2
    have hd : DifferentiableAt ℂ F y := hy.differentiableAt (by norm_num)
    ext v
    rw [dcEuclid_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, dcEuclid_apply,
      fderiv_comp y (hy2.differentiableAt (by norm_num)) (hd.restrictScalars ℝ),
      hd.fderiv_restrictScalars ℝ]
    simp
  rw [ddcEuclid, h1.extDeriv_eq]
  have hdc : DifferentiableAt ℝ (dcEuclid h) (F z) := by
    rw [dcEuclid_eq]
    exact (dcHessian n).differentiableAt.comp _
      ((hh.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num))
  rw [extDeriv_pullback hdc hFR (by simp),
    (hF.differentiableAt (by simp)).fderiv_restrictScalars ℝ]
  rfl

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
