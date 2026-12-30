/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.DdcEuclidean
public import MathlibExt.Analysis.Complex.ComplexHessian
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Second derivatives along a vector

The second derivative `secondDeriv G z u` of a real function on `ℂⁿ` along a vector, the diagonal of
the real Hessian `MetaMathlibExt.realHessian`, with its sum, product and chain rules. For `h` of
class `C²` at the point, the value of `d dᶜ h` on `(u, iu)` is the sum of the second derivatives of
`h` along `u` and along `iu` (`ddcEuclid_quad`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set
open scoped ContDiff Topology

variable {n : ℕ}

-- The second derivative of a real function `G` on `ℂⁿ` at `z` along the vector `u`: the value of
-- the real Hessian of `G` at `z` on `u` and `u`.
def secondDeriv (G : En n → ℝ) (z u : En n) : ℝ := MetaMathlibExt.realHessian G z u u

theorem secondDeriv_eq (G : En n → ℝ) (z u : En n) :
    secondDeriv G z u = fderiv ℝ (fderiv ℝ G) z u u := rfl

theorem ddcEuclid_quad {h : En n → ℝ} {z : En n} (hh : ContDiffAt ℝ 2 h z) (u : En n) :
    ddcEuclid h z ![u, I • u] = secondDeriv h z u + secondDeriv h z (I • u) := by
  rw [ddcEuclid_apply hh, I_smul_I, map_neg, secondDeriv_eq, secondDeriv_eq]; ring

theorem secondDeriv_congr {g h : En n → ℝ} {z : En n} (he : g =ᶠ[𝓝 z] h) (u : En n) :
    secondDeriv g z u = secondDeriv h z u := by
  have h1 : fderiv ℝ g =ᶠ[𝓝 z] fderiv ℝ h := he.fderiv
  rw [secondDeriv_eq, secondDeriv_eq, h1.fderiv_eq]

theorem secondDeriv_add {g h : En n → ℝ} {z : En n} (hg : ContDiffAt ℝ 2 g z)
    (hh : ContDiffAt ℝ 2 h z)
    (u : En n) : secondDeriv (fun y ↦ g y + h y) z u = secondDeriv g z u + secondDeriv h z u := by
  have h0 : fderiv ℝ (fun y ↦ g y + h y) =ᶠ[𝓝 z] fun y ↦ fderiv ℝ g y + fderiv ℝ h y := by
    filter_upwards [hg.eventually (by simp), hh.eventually (by simp)] with y h1 h2
    exact fderiv_add (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  have h1 := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 := (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h3 : fderiv ℝ (fun y ↦ fderiv ℝ g y + fderiv ℝ h y) z = _ := fderiv_add h1 h2
  rw [secondDeriv_eq, h0.fderiv_eq, h3]
  rfl

theorem secondDeriv_const (c : ℝ) (z u : En n) : secondDeriv (fun _ : En n ↦ c) z u = 0 := by
  have : fderiv ℝ (fun _ : En n ↦ c) = fun _ ↦ 0 := by funext y; simp
  rw [secondDeriv_eq, this]; simp

theorem secondDeriv_sum {ι : Type*} (s : Finset ι) {g : ι → En n → ℝ} {z : En n}
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) z) (u : En n) :
    secondDeriv (fun y ↦ ∑ i ∈ s, g i y) z u = ∑ i ∈ s, secondDeriv (g i) z u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using secondDeriv_const 0 z u
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [secondDeriv_add (hg a (by simp)) (ContDiffAt.sum fun i hi ↦ hg i (by simp [hi])),
      ih fun i hi ↦ hg i (by simp [hi])]

theorem secondDeriv_mul {g h : En n → ℝ} {z : En n} (hg : ContDiffAt ℝ 2 g z)
    (hh : ContDiffAt ℝ 2 h z) (u : En n) :
    secondDeriv (fun y ↦ g y * h y) z u = g z * secondDeriv h z u +
        2 * (fderiv ℝ g z u * fderiv ℝ h z u) + h z * secondDeriv g z u := by
  have h0 : fderiv ℝ (fun y ↦ g y * h y) =ᶠ[𝓝 z]
      fun y ↦ g y • fderiv ℝ h y + h y • fderiv ℝ g y := by
    filter_upwards [hg.eventually (by simp), hh.eventually (by simp)] with y h1 h2
    exact fderiv_mul (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  have h1 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h3 := (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h4 := (hh.differentiableAt (by norm_num)).hasFDerivAt
  have h5 : fderiv ℝ (fun y ↦ g y • fderiv ℝ h y + h y • fderiv ℝ g y) z = _ :=
    ((h3.smul h2).add (h4.smul h1)).fderiv
  rw [secondDeriv_eq, h0.fderiv_eq, h5]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    secondDeriv_eq]
  ring

theorem secondDeriv_comp {φ : ℝ → ℝ} {G : En n → ℝ} {z : En n} (hφ : ContDiffAt ℝ 2 φ (G z))
    (hG : ContDiffAt ℝ 2 G z) (u : En n) :
    secondDeriv (fun y ↦ φ (G y)) z u =
      deriv (deriv φ) (G z) * (fderiv ℝ G z u) ^ 2 + deriv φ (G z) * secondDeriv G z u := by
  have h0 : fderiv ℝ (fun y ↦ φ (G y)) =ᶠ[𝓝 z] fun y ↦ deriv φ (G y) • fderiv ℝ G y := by
    filter_upwards [hG.eventually (by simp), hG.continuousAt.eventually (hφ.eventually (by simp))]
      with y h1 h2
    exact ((h2.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt y
      (h1.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h1 := ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hdφ : DifferentiableAt ℝ (deriv φ) (G z) := by
    have h2 : ContDiffAt ℝ 1 (fderiv ℝ φ) (G z) := hφ.fderiv_right (by norm_num)
    have h3 : deriv φ = fun t ↦ fderiv ℝ φ t 1 := by funext t; simp
    rw [h3]
    exact (h2.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
  have h2 : HasFDerivAt (fun y ↦ deriv φ (G y)) _ z := hdφ.hasDerivAt.comp_hasFDerivAt z
    (hG.differentiableAt (by norm_num)).hasFDerivAt
  have h5 : fderiv ℝ (fun y ↦ deriv φ (G y) • fderiv ℝ G y) z = _ := (h2.smul h1).fderiv
  rw [secondDeriv_eq, h0.fderiv_eq, h5]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    secondDeriv_eq]
  ring

theorem secondDeriv_exp {G : En n → ℝ} {z : En n} (hG : ContDiffAt ℝ 2 G z) (u : En n) :
    secondDeriv (fun y ↦ Real.exp (G y)) z u =
      Real.exp (G z) * ((fderiv ℝ G z u) ^ 2 + secondDeriv G z u) := by
  rw [secondDeriv_comp Real.contDiff_exp.contDiffAt hG]
  simp only [Real.deriv_exp]
  ring

theorem secondDeriv_log {G : En n → ℝ} {z : En n} (hG : ContDiffAt ℝ 2 G z) (h0 : G z ≠ 0)
    (u : En n) :
    secondDeriv (fun y ↦ Real.log (G y)) z u =
      secondDeriv G z u / G z - (fderiv ℝ G z u / G z) ^ 2 := by
  rw [secondDeriv_comp (Real.contDiffAt_log.mpr h0) hG]
  have h1 : deriv (deriv Real.log) (G z) = - ((G z) ^ 2)⁻¹ := by
    rw [Real.deriv_log', deriv_inv]
  rw [h1, Real.deriv_log]
  field_simp
  ring

theorem secondDeriv_const_mul {G : En n → ℝ} {z : En n} (hG : ContDiffAt ℝ 2 G z) (c : ℝ)
    (u : En n) : secondDeriv (fun y ↦ c * G y) z u = c * secondDeriv G z u := by
  rw [secondDeriv_mul contDiffAt_const hG, secondDeriv_const]
  simp

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
