/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.HeatTransfer.PeriodicHalfLineConduction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic heat conduction on a half-line: fixtures

Checks for `PhyslibExt.HeatTransfer.PeriodicHalfLineConduction`.

## i. Overview

These are elaboration and non-vacuity checks, not new results.

## ii. Key results

- For $k>0$ and $\omega>0$, the attenuated and delayed wave
  $A_0 e^{-\beta x} \cos(\omega t - \beta x)$ with $\beta = \sqrt{\omega / (2k)}$ is a bounded
  steady periodic response.
- For $k>0$, $\omega>0$ and $A_0>0$, the growing wave $A_0 e^{\beta x} \cos(\omega t + \beta x)$
  solves the heat equation and has the right surface temperature, but its complex depth amplitude
  is unbounded, so it is not a bounded steady periodic response.
- For a nonzero amplitude the zero field is not one; for the amplitude $0$ it is.
-/

namespace PhyslibExtTest.HeatTransfer.PeriodicHalfLineConductionTest

open PhyslibExt.HeatTransfer.PeriodicHalfLineConduction

/-- The value at depth $x$ and time $t$ of the field
$e^{-\beta x} (a \cos(\omega t - \beta x) + b \sin(\omega t - \beta x))$. -/
noncomputable def mode (β ω a b x t : ℝ) : ℝ :=
  Real.exp (-β * x) * (a * Real.cos (ω * t - β * x) + b * Real.sin (ω * t - β * x))

lemma contDiff_mode (β ω a b : ℝ) : ContDiff ℝ 2 (Function.uncurry (mode β ω a b)) := by
  change ContDiff ℝ 2 fun p : ℝ × ℝ => mode β ω a b p.1 p.2
  unfold mode
  fun_prop

lemma hasDerivAt_mode_depth (β ω a b x t : ℝ) :
    HasDerivAt (fun y => mode β ω a b y t) (mode β ω (-β * (a + b)) (β * (a - b)) x t) x := by
  have hE : HasDerivAt (fun y : ℝ => Real.exp (-β * y)) (Real.exp (-β * x) * (-β * 1)) x :=
    ((hasDerivAt_id x).const_mul (-β)).exp
  have hA : HasDerivAt (fun y : ℝ => ω * t - β * y) (-(β * 1)) x := by
    simpa using ((hasDerivAt_id x).const_mul β).const_sub (ω * t)
  refine (hE.mul ((hA.cos.const_mul a).add (hA.sin.const_mul b))).congr_deriv ?_
  unfold mode
  simp only [Pi.add_apply]
  ring

lemma hasDerivAt_mode_time (β ω a b x t : ℝ) :
    HasDerivAt (fun s => mode β ω a b x s) (mode β ω (b * ω) (-(a * ω)) x t) t := by
  have hA : HasDerivAt (fun s : ℝ => ω * s - β * x) (ω * 1) t :=
    ((hasDerivAt_id t).const_mul ω).sub_const (β * x)
  refine (((hA.cos.const_mul a).add (hA.sin.const_mul b)).const_mul
    (Real.exp (-β * x))).congr_deriv ?_
  unfold mode
  ring

lemma heat_mode {k β ω A₀ : ℝ} (h : 2 * k * (β * β) = ω) (x t : ℝ) :
    deriv (fun s => mode β ω A₀ 0 x s) t = k * iteratedDeriv 2 (fun y => mode β ω A₀ 0 y t) x := by
  have h1 : deriv (fun y => mode β ω A₀ 0 y t) =
      fun y => mode β ω (-β * (A₀ + 0)) (β * (A₀ - 0)) y t :=
    funext fun y => (hasDerivAt_mode_depth β ω A₀ 0 y t).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, (hasDerivAt_mode_depth β ω _ _ x t).deriv,
    (hasDerivAt_mode_time β ω A₀ 0 x t).deriv]
  unfold mode
  linear_combination (Real.exp (-β * x) * A₀ * Real.sin (ω * t - β * x)) * h

/-- For $k>0$ and $\omega>0$, the attenuated and delayed wave
$A_0 e^{-\beta x} \cos(\omega t - \beta x)$, with $\beta = \sqrt{\omega / (2k)}$, is a bounded
steady periodic response. -/
example {k ω A₀ : ℝ} (hk : 0 < k) (hω : 0 < ω) :
    IsBoundedSteadyPeriodicResponse k ω A₀ (mode (Real.sqrt (ω / (2 * k))) ω A₀ 0) := by
  set β := Real.sqrt (ω / (2 * k)) with hβ
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hββ : 2 * k * (β * β) = ω := by
    rw [hβ, Real.mul_self_sqrt (by positivity)]
    field_simp
  refine ⟨(contDiff_mode β ω A₀ 0).contDiffOn, (contDiff_mode β ω A₀ 0).continuous.continuousOn,
    fun x t _ => heat_mode hββ x t, fun t => by simp [mode], ?_⟩
  refine ⟨fun x => (A₀ : ℂ) * Complex.exp (-(1 + Complex.I) * β * x), by simp, ⟨|A₀|, ?_⟩, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-(1 + Complex.I) * (β : ℂ) * (x : ℂ)).re = -(β * x) := by simp
    rw [hre]
    have : Real.exp (-(β * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith [abs_nonneg A₀]
  · intro x t _
    have hz : (A₀ : ℂ) * Complex.exp (-(1 + Complex.I) * β * x) *
        Complex.exp (ω * t * Complex.I) =
        (A₀ : ℂ) * Complex.exp (-(1 + Complex.I) * β * x + ω * t * Complex.I) := by
      rw [Complex.exp_add]
      ring
    rw [hz, Complex.re_ofReal_mul, Complex.exp_re]
    have hre : (-(1 + Complex.I) * (β : ℂ) * (x : ℂ) + ω * t * Complex.I).re = -β * x := by simp
    have him : (-(1 + Complex.I) * (β : ℂ) * (x : ℂ) + ω * t * Complex.I).im = ω * t - β * x := by
      simp
      ring
    rw [hre, him]
    simp only [mode, zero_mul, add_zero]
    ring

/-- For $k>0$, $\omega>0$ and $A_0>0$, the growing wave $A_0 e^{\beta x} \cos(\omega t + \beta x)$
solves the heat equation with surface temperature $A_0 \cos(\omega t)$, yet fails the definition:
its complex depth amplitude has modulus $A_0 e^{\beta x}$, which is unbounded. -/
example {k ω A₀ : ℝ} (hk : 0 < k) (hω : 0 < ω) (hA : 0 < A₀) :
    (∀ x t : ℝ, deriv (fun s => mode (-Real.sqrt (ω / (2 * k))) ω A₀ 0 x s) t =
      k * iteratedDeriv 2 (fun y => mode (-Real.sqrt (ω / (2 * k))) ω A₀ 0 y t) x) ∧
    (∀ t : ℝ, mode (-Real.sqrt (ω / (2 * k))) ω A₀ 0 0 t = A₀ * Real.cos (ω * t)) ∧
    ¬ IsBoundedSteadyPeriodicResponse k ω A₀ (mode (-Real.sqrt (ω / (2 * k))) ω A₀ 0) := by
  set β := Real.sqrt (ω / (2 * k)) with hβ
  have hβpos : 0 < β := Real.sqrt_pos.2 (by positivity)
  have hββ : 2 * k * (-β * -β) = ω := by
    rw [neg_mul_neg, hβ, Real.mul_self_sqrt (by positivity)]
    field_simp
  refine ⟨fun x t => heat_mode hββ x t, fun t => by simp [mode], ?_⟩
  rintro ⟨-, -, -, -, X, -, ⟨C, hC⟩, hform⟩
  have hnorm : ∀ x : ℝ, 0 ≤ x → ‖X x‖ = A₀ * Real.exp (β * x) := by
    intro x hx
    have h0 := hform x 0 hx
    have h1 := hform x (Real.pi / 2 / ω) hx
    have hq : (ω : ℂ) * ((Real.pi / 2 / ω : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    simp only [mode, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      add_zero, neg_neg] at h0 h1
    rw [hq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul,
      Complex.mul_I_re] at h1
    have hre : (X x).re = A₀ * Real.exp (β * x) * Real.cos (β * x) := by
      rw [← h0, zero_sub, neg_mul, neg_neg]
      ring
    have him : (X x).im = A₀ * Real.exp (β * x) * Real.sin (β * x) := by
      have hc : Real.cos (ω * (Real.pi / 2 / ω) - -β * x) = -Real.sin (β * x) := by
        have : ω * (Real.pi / 2 / ω) - -β * x = Real.pi / 2 + β * x := by
          field_simp
          ring
        rw [this, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      rw [hc] at h1
      linarith
    have hsq : ‖X x‖ ^ 2 = (A₀ * Real.exp (β * x)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      linear_combination (A₀ * Real.exp (β * x)) ^ 2 * Real.cos_sq_add_sin_sq (β * x)
    have hpos : 0 ≤ A₀ * Real.exp (β * x) := by positivity
    nlinarith [norm_nonneg (X x), sq_nonneg (‖X x‖ - A₀ * Real.exp (β * x)),
      sq_nonneg (‖X x‖ + A₀ * Real.exp (β * x))]
  have hgrow : Filter.Tendsto (fun x : ℝ => A₀ * Real.exp (β * x)) Filter.atTop Filter.atTop :=
    (Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hβpos)).const_mul_atTop hA
  obtain ⟨x, hxC, hx0, hxbig⟩ :=
    (hC.and ((Filter.eventually_ge_atTop (0 : ℝ)).and (hgrow.eventually_gt_atTop C))).exists
  rw [hnorm x hx0] at hxC
  linarith

/-- For a nonzero amplitude the zero field is not a response: its surface temperature is not
$A_0 \cos(\omega t)$. -/
example (k ω A₀ : ℝ) (hA : A₀ ≠ 0) : ¬ IsBoundedSteadyPeriodicResponse k ω A₀ fun _ _ => 0 := by
  rintro ⟨-, -, -, hsurf, -⟩
  have h := hsurf 0
  simp only [mul_zero, Real.cos_zero, mul_one] at h
  exact hA h.symm

/-- For the amplitude $A_0 = 0$ the zero field is a response, whatever $k$ and $\omega$. -/
example (k ω : ℝ) : IsBoundedSteadyPeriodicResponse k ω 0 fun _ _ => 0 := by
  refine ⟨contDiffOn_const, continuousOn_const, fun x t _ => by simp,
    fun t => by simp, fun _ => 0, rfl, ⟨0, by simp⟩, fun x t _ => by simp⟩

end PhyslibExtTest.HeatTransfer.PeriodicHalfLineConductionTest
