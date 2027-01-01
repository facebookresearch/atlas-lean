/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import MathlibExt.Analysis.Fourier.EndpointEigenfunctions

/-!
# Tests for eigenfunctions with Neumann or periodic endpoint conditions

* For `a < b` and `y` twice continuously differentiable on `[a, b]`, both one-sided slopes used at
  the ends are genuine one-sided derivatives.
* Neumann on `[0, π]`: `cos` is an eigenfunction at `μ = 1`, the constant `1` at `μ = 0`, and
  `sin` fails the condition at `0` for `μ = 1`.
* Periodic on `[-π, π]`: `sin` and `cos` are eigenfunctions at `μ = 1`.
* Each eigenspace contains the zero function, which is never an eigenfunction.
* The Neumann eigenspace is closed under addition.
-/

namespace MathlibExtTest.Analysis.Fourier.EndpointEigenfunctions

open Real Set MathlibExt.Analysis.Fourier

/-- For $a < b$ and $y$ of class $C^2$ on $[a, b]$, the slope used at $a$ is a genuine right
derivative of $y$ there. -/
example {a b : ℝ} {y : ℝ → ℝ} (hab : a < b) (hy : ContDiffOn ℝ 2 y (Icc a b)) :
    HasDerivWithinAt y (derivWithin y (Ioi a) a) (Ioi a) a :=
  (((hy.differentiableOn (by norm_num)) a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin
    (nhdsWithin_mono a Ioi_subset_Ici_self (Icc_mem_nhdsGE hab))).hasDerivWithinAt

/-- For $a < b$ and $y$ of class $C^2$ on $[a, b]$, the slope used at $b$ is a genuine left
derivative of $y$ there. -/
example {a b : ℝ} {y : ℝ → ℝ} (hab : a < b) (hy : ContDiffOn ℝ 2 y (Icc a b)) :
    HasDerivWithinAt y (derivWithin y (Iio b) b) (Iio b) b :=
  (((hy.differentiableOn (by norm_num)) b ⟨hab.le, le_rfl⟩).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLT hab)).hasDerivWithinAt

/-- On $[0, \pi]$, $\cos$ is a Neumann eigenfunction at $\mu = 1$. -/
example : IsNeumannEigenfunction 0 π 1 cos := by
  refine ⟨⟨pi_pos, contDiff_cos.contDiffOn, fun x _ ↦ ?_, ?_, ?_⟩, 0, ⟨le_rfl, pi_pos.le⟩,
    by rw [cos_zero]; exact one_ne_zero⟩
  · simp
  · rw [(hasDerivAt_cos 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _), sin_zero,
      neg_zero]
  · rw [(hasDerivAt_cos π).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _), sin_pi,
      neg_zero]

/-- On $[0, \pi]$, the constant $1$ is a Neumann eigenfunction at $\mu = 0$, so $0$ is a Neumann
eigenvalue there. -/
example : IsNeumannEigenvalue 0 π 0 := by
  refine ⟨fun _ ↦ 1, ⟨pi_pos, contDiffOn_const, fun x _ ↦ ?_, ?_, ?_⟩, 0, ⟨le_rfl, pi_pos.le⟩,
    one_ne_zero⟩
  · simp
  · exact (hasDerivAt_const 0 (1 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
  · exact (hasDerivAt_const π (1 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _)

/-- On $[0, \pi]$, $\sin$ solves $y'' + y = 0$ but has slope $1$ at $0$, so it is not a Neumann
eigenfunction at $\mu = 1$. -/
example : ¬ IsNeumannEigenfunction 0 π 1 sin := by
  rintro ⟨⟨-, -, -, h0, -⟩, -⟩
  rw [(hasDerivAt_sin 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _), cos_zero] at h0
  exact one_ne_zero h0

/-- On $[-\pi, \pi]$, $\sin$ is a periodic eigenfunction at $\mu = 1$. -/
example : IsPeriodicEigenfunction (-π) π 1 sin := by
  refine ⟨⟨by linarith [pi_pos], contDiff_sin.contDiffOn, fun x _ ↦ ?_, ?_, ?_⟩, π / 2,
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, by rw [sin_pi_div_two]; exact one_ne_zero⟩
  · simp only [Real.deriv_sin, Real.deriv_cos', one_mul, neg_add_cancel]
  · rw [sin_neg, sin_pi, neg_zero]
  · rw [(hasDerivAt_sin (-π)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _),
      (hasDerivAt_sin π).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _), cos_neg]

/-- On $[-\pi, \pi]$, $\cos$ is a periodic eigenfunction at $\mu = 1$. -/
example : IsPeriodicEigenfunction (-π) π 1 cos := by
  refine ⟨⟨by linarith [pi_pos], contDiff_cos.contDiffOn, fun x _ ↦ ?_, cos_neg π, ?_⟩, 0,
    ⟨by linarith [pi_pos], pi_pos.le⟩, by rw [cos_zero]; exact one_ne_zero⟩
  · simp
  · rw [(hasDerivAt_cos (-π)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _),
      (hasDerivAt_cos π).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _), sin_neg,
      sin_pi, neg_zero, neg_zero]

/-- For $a < b$, the Neumann eigenspace contains the zero function, which is not a Neumann
eigenfunction. -/
example {a b : ℝ} (hab : a < b) (μ : ℝ) :
    (fun _ ↦ 0) ∈ neumannEigenspace a b μ ∧ ¬ IsNeumannEigenfunction a b μ fun _ ↦ 0 := by
  refine ⟨⟨hab, contDiffOn_const, fun x _ ↦ by simp, ?_, ?_⟩, fun ⟨_, x, _, hx⟩ ↦ hx rfl⟩
  · exact (hasDerivAt_const a (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
  · exact (hasDerivAt_const b (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _)

/-- For $a < b$, the periodic eigenspace contains the zero function, which is not a periodic
eigenfunction. -/
example {a b : ℝ} (hab : a < b) (μ : ℝ) :
    (fun _ ↦ 0) ∈ periodicEigenspace a b μ ∧ ¬ IsPeriodicEigenfunction a b μ fun _ ↦ 0 :=
  ⟨⟨hab, contDiffOn_const, fun x _ ↦ by simp, rfl,
    ((hasDerivAt_const a (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)).trans
      ((hasDerivAt_const b (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _)).symm⟩,
    fun ⟨_, x, _, hx⟩ ↦ hx rfl⟩

/-- The Neumann eigenspace is closed under addition. -/
example {a b μ : ℝ} {y z : ℝ → ℝ} (hy : y ∈ neumannEigenspace a b μ)
    (hz : z ∈ neumannEigenspace a b μ) : (fun x ↦ y x + z x) ∈ neumannEigenspace a b μ := by
  obtain ⟨hab, hyC, hyE, hya, hyb⟩ := hy
  obtain ⟨-, hzC, hzE, hza, hzb⟩ := hz
  have hd : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f (Icc a b) → ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x :=
    fun hf x hx ↦ ((hf.differentiableOn (by norm_num)) x (Ioo_subset_Icc_self hx)).differentiableAt
      (Icc_mem_nhds hx.1 hx.2)
  have hd' : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f (Icc a b) → ∀ x ∈ Ioo a b,
      DifferentiableAt ℝ (deriv f) x := fun hf x hx ↦
    ((((hf.mono Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
      (by norm_num)).differentiableOn (by norm_num)) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)
  have hdA : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f (Icc a b) → DifferentiableWithinAt ℝ f (Ioi a) a :=
    fun hf ↦ ((hf.differentiableOn (by norm_num)) a ⟨le_rfl, hab.le⟩).mono_of_mem_nhdsWithin
      (nhdsWithin_mono a Ioi_subset_Ici_self (Icc_mem_nhdsGE hab))
  have hdB : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 2 f (Icc a b) → DifferentiableWithinAt ℝ f (Iio b) b :=
    fun hf ↦ ((hf.differentiableOn (by norm_num)) b ⟨hab.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsLT hab)
  refine ⟨hab, hyC.add hzC, fun x hx ↦ ?_, ?_, ?_⟩
  · have hev : deriv (fun w ↦ y w + z w) =ᶠ[nhds x] fun w ↦ deriv y w + deriv z w := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with w hw
      exact deriv_fun_add (hd hyC w hw) (hd hzC w hw)
    rw [hev.deriv_eq, deriv_fun_add (hd' hyC x hx) (hd' hzC x hx)]
    beta_reduce
    linear_combination hyE x hx + hzE x hx
  · rw [derivWithin_fun_add (hdA hyC) (hdA hzC), hya, hza, add_zero]
  · rw [derivWithin_fun_add (hdB hyC) (hdB hzC), hyb, hzb, add_zero]

end MathlibExtTest.Analysis.Fourier.EndpointEigenfunctions
