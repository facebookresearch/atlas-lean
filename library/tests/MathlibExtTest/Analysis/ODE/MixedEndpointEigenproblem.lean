/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import MathlibExt.Analysis.ODE.MixedEndpointEigenproblem

/-!
# Tests for the mixed value and slope eigenproblem on `[0, π / 2]`

* For `y` twice continuously differentiable on `[0, π / 2]`, the slope `derivWithin y
  (Iio (π / 2)) (π / 2)` is a genuine left derivative, so the slope condition is not met by the
  default value of `derivWithin`.
* `sin` is an eigenfunction at `μ = 1`, so `1` is an eigenvalue.
* `x ↦ sin (2 x)` solves `-y'' = 4 y` with `y 0 = 0`, but its left slope at `π / 2` is `-2`, so it
  is not an eigenfunction.
* The zero function is never an eigenfunction.
* `0` is not an eigenvalue.
-/

namespace MathlibExtTest.Analysis.ODE.MixedEndpointEigenproblem

open Real Set MathlibExt.Analysis.ODE

/-- For $y$ twice continuously differentiable on $[0, \pi/2]$, the slope used at $\pi/2$ is a
genuine left derivative of $y$ there. -/
example {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Icc 0 (π / 2))) :
    HasDerivWithinAt y (derivWithin y (Iio (π / 2)) (π / 2)) (Iio (π / 2)) (π / 2) :=
  (((hy.differentiableOn (by norm_num)) (π / 2) ⟨by positivity, le_rfl⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT (by positivity))).hasDerivWithinAt

/-- The sine function is an eigenfunction at $\mu = 1$. -/
example : IsMixedEndpointEigenfunction 1 sin := by
  refine ⟨contDiff_sin.contDiffOn, fun x _ ↦ ?_, sin_zero, ?_, π / 2,
    ⟨by positivity, le_rfl⟩, by rw [sin_pi_div_two]; exact one_ne_zero⟩
  · simp only [Real.deriv_sin, Real.deriv_cos', neg_neg, one_mul]
  · rw [(hasDerivAt_sin (π / 2)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _),
      cos_pi_div_two]

/-- So $1$ is an eigenvalue. -/
example : IsMixedEndpointEigenvalue 1 := by
  refine ⟨sin, contDiff_sin.contDiffOn, fun x _ ↦ ?_, sin_zero, ?_, π / 2,
    ⟨by positivity, le_rfl⟩, by rw [sin_pi_div_two]; exact one_ne_zero⟩
  · simp only [Real.deriv_sin, Real.deriv_cos', neg_neg, one_mul]
  · rw [(hasDerivAt_sin (π / 2)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _),
      cos_pi_div_two]

/-- The map $x \mapsto \sin 2x$ solves $-y'' = 4y$ on $(0, \pi/2)$ with $y(0) = 0$, but its left
slope at $\pi/2$ is $2 \cos \pi = -2$, so it is not an eigenfunction at $\mu = 4$. -/
example :
    (∀ x ∈ Ioo 0 (π / 2), -deriv (deriv fun x ↦ sin (2 * x)) x = 4 * sin (2 * x)) ∧
      sin (2 * 0) = 0 ∧ ¬ IsMixedEndpointEigenfunction 4 fun x ↦ sin (2 * x) := by
  have hd : ∀ x, HasDerivAt (fun x ↦ sin (2 * x)) (2 * cos (2 * x)) x := fun x ↦ by
    convert ((hasDerivAt_id' x).const_mul 2).sin using 1
    ring
  have hdd : ∀ x, HasDerivAt (fun x ↦ 2 * cos (2 * x)) (-(4 * sin (2 * x))) x := fun x ↦ by
    convert (((hasDerivAt_id' x).const_mul 2).cos).const_mul 2 using 1
    ring
  have hderiv : deriv (fun x ↦ sin (2 * x)) = fun x ↦ 2 * cos (2 * x) := deriv_eq hd
  refine ⟨fun x _ ↦ ?_, by simp, ?_⟩
  · rw [hderiv, (hdd x).deriv, neg_neg]
  · rintro ⟨-, -, -, hslope, -⟩
    rw [(hd (π / 2)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _),
      show 2 * (π / 2) = π by ring, cos_pi] at hslope
    norm_num at hslope

/-- The zero function is never an eigenfunction. -/
example (μ : ℝ) : ¬ IsMixedEndpointEigenfunction μ fun _ ↦ 0 := by
  rintro ⟨-, -, -, -, x, -, hx⟩
  exact hx rfl

/-- The parameter $0$ is not an eigenvalue: from $y'' = 0$ the slope is constant, hence $0$ by the
condition at $\pi/2$, and then $y$ is constant, hence $0$ by the condition at $0$. -/
example : ¬ IsMixedEndpointEigenvalue 0 := by
  rintro ⟨y, hy, hode, hy0, hslope, x₀, hx₀, hne⟩
  have hπ : (0 : ℝ) < π / 2 := by positivity
  set g := derivWithin y (Icc 0 (π / 2)) with hg
  have hu : UniqueDiffOn ℝ (Icc 0 (π / 2)) := uniqueDiffOn_Icc hπ
  have hgC : ContDiffOn ℝ 1 g (Icc 0 (π / 2)) := hy.derivWithin hu (by norm_num)
  have hgcont : ContinuousOn g (Icc 0 (π / 2)) := hgC.continuousOn
  -- On the interior, `g` is `deriv y`.
  have hgint : ∀ x ∈ Ioo 0 (π / 2), g =ᶠ[nhds x] deriv y := fun x hx ↦ by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)
  have hg' : ∀ x ∈ Ioo 0 (π / 2), HasDerivAt g 0 x := fun x hx ↦ by
    have hgd : DifferentiableAt ℝ g x :=
      ((hgC.differentiableOn (by norm_num)) x (Ioo_subset_Icc_self hx)).differentiableAt
        (Icc_mem_nhds hx.1 hx.2)
    have h0 : deriv (deriv y) x = 0 := by have := hode x hx; linarith
    have h1 : deriv g x = 0 := by rw [(hgint x hx).deriv_eq, h0]
    rw [← h1]
    exact hgd.hasDerivAt
  -- The slope at `π / 2` from the left is `g (π / 2)`, which is `0`.
  have hdiffR : DifferentiableWithinAt ℝ y (Icc 0 (π / 2)) (π / 2) :=
    (hy.differentiableOn (by norm_num)) (π / 2) ⟨hπ.le, le_rfl⟩
  have hgR : g (π / 2) = 0 := by
    have h1 := hdiffR.hasDerivWithinAt
    have h2 := (h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hπ)).derivWithin
      (uniqueDiffWithinAt_Iio _)
    rw [← hg] at h2
    rw [← h2, hslope]
  -- `g` is constant on `[0, π / 2]`, hence `0`.
  have hgz : ∀ x ∈ Icc 0 (π / 2), g x = 0 := fun x hx ↦ by
    rcases hx.2.lt_or_eq with hlt | heq
    · obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope g hlt (hgcont.mono (Icc_subset_Icc hx.1 le_rfl))
        fun z hz ↦ (hg' z ⟨hx.1.trans_lt hz.1, hz.2⟩).differentiableAt.differentiableWithinAt
      rw [(hg' c ⟨hx.1.trans_lt hc.1, hc.2⟩).deriv, hgR, eq_div_iff (sub_ne_zero.2 hlt.ne')] at hcd
      linarith
    · rw [heq, hgR]
  -- Then `y` is constant on `[0, π / 2]`, hence `0`.
  have hyz : ∀ x ∈ Icc 0 (π / 2), y x = y 0 :=
    constant_of_derivWithin_zero (hy.differentiableOn (by norm_num)) fun x hx ↦
      hgz x (Ico_subset_Icc_self hx)
  exact hne (by rw [hyz x₀ hx₀, hy0])

end MathlibExtTest.Analysis.ODE.MixedEndpointEigenproblem
