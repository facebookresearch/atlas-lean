/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.EntireHeatThreshold.Radial
public import MathlibExt.Analysis.PDE.EntireHeatThreshold.Kernel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A stationary solution from the radial profile

The argument of the profile is half the squared norm, so the Laplacian calculation also
applies at the origin.
-/

noncomputable section

open InnerProductSpace Laplacian
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.PDE.EntireHeatThreshold

variable {N : ℕ} {p : ℝ}
local notation "X" => EuclideanSpace ℝ (Fin N)

private def radiusVar (x : X) := ‖x‖ ^ 2 / 2

private lemma radius_deriv (x : X) : HasFDerivAt radiusVar (innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (2 : ℝ)⁻¹
  unfold radiusVar
  simp only [div_eq_mul_inv]
  convert h using 1
  ext y
  simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
  ring

private lemma radial_laplacian {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : X) :
    Δ (f ∘ radiusVar) x = N * deriv f (radiusVar x) +
      2 * radiusVar x * deriv (deriv f) (radiusVar x) := by
  let L : X →L[ℝ] X →L[ℝ] ℝ := innerSL ℝ
  let c := deriv f ∘ radiusVar (N := N)
  have he : fderiv ℝ (f ∘ radiusVar) = fun y => c y • L y := by
    funext y
    exact ((hf.differentiable (by norm_num) (radiusVar y)).hasDerivAt.comp_hasFDerivAt
      y (radius_deriv y)).fderiv
  have hc : HasFDerivAt c (deriv (deriv f) (radiusVar x) • L x) x :=
    (hf.differentiable_deriv_two (radiusVar x)).hasDerivAt.comp_hasFDerivAt x (radius_deriv x)
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have diag (i : Fin N) : iteratedFDeriv ℝ 2 (f ∘ radiusVar) x ![b i, b i] =
      c x + deriv (deriv f) (radiusVar x) * ⟪x, b i⟫ ^ 2 := by
    rw [iteratedFDeriv_two_apply, he, fderiv_fun_smul hc.differentiableAt
      L.differentiableAt, hc.fderiv, L.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    change c x * ⟪b i, b i⟫ + deriv (deriv f) (radiusVar x) * ⟪x, b i⟫ * ⟪x, b i⟫ = _
    rw [real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one]
    ring
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp_rw [diag, Finset.sum_add_distrib, ← Finset.mul_sum, OrthonormalBasis.sum_sq_inner_left,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [c, Function.comp_apply, radiusVar]
  ring

/-- For `N ≥ 1`, `p > 1` and `N + 2 ≤ p(N-2)`, there exists a `C²` profile `f` with `f 0 = 1`
giving an entire positive stationary solution `u(x,t) = f (‖x‖²/2)` bounded by one, jointly `C²`
in space and time, of `u_t - Δu = u^p`. -/
public theorem stationary_solution (hN : 1 ≤ N) (hp : 1 < p)
    (hcrit : (N : ℝ) + 2 ≤ p * (N - 2 : ℝ)) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ f 0 = 1 ∧
      let u : X × ℝ → ℝ := fun z => f (‖z.1‖ ^ 2 / 2)
      ContDiff ℝ 2 u ∧ (∀ z, 0 < u z ∧ u z ≤ 1) ∧ ∀ z, heatOp u z = u z ^ p := by
  obtain ⟨f, hf, h0, he⟩ := radial_profile hN hp hcrit
  refine ⟨f, hf, h0, ?_⟩
  intro u
  have hn (x : X) : 0 ≤ radiusVar x := by unfold radiusVar; positivity
  refine ⟨hf.comp (((contDiff_norm_sq ℝ).comp contDiff_fst).div_const 2), ?_, ?_⟩
  · exact fun z => ⟨(he _ (hn z.1)).1, (he _ (hn z.1)).2.1⟩
  intro z
  change deriv (fun _ : ℝ => u z) z.2 - Δ (f ∘ radiusVar) z.1 = f (radiusVar z.1) ^ p
  rw [deriv_const', radial_laplacian hf, (he _ (hn z.1)).2.2]
  ring

end MathlibExt.Analysis.PDE.EntireHeatThreshold
