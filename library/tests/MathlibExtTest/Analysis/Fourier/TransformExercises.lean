/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.TransformExercises
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Complex MeasureTheory Set

/- Let $a,b,u\in\mathbb R$ with $a\le b$. With $i$ the imaginary unit, the Fourier transform at $u$
of the indicator of $[a,b]$, with kernel $x\mapsto e^{iux}$, equals $\int_a^b e^{iux}\,dx$. This
identity is proved here. See also R. F. Bass, *Real Analysis for Graduate Students*, v5.0,
Exercise 16.1, p. 169 (not read; unverified). -/
private theorem integral_exp_indicator {a b : ℝ} (hab : a ≤ b) (u : ℝ) :
    ∫ x : ℝ, exp (u * x * I) * (Icc a b).indicator (fun _ ↦ (1 : ℂ)) x =
      ∫ x in a..b, exp (u * I * x) := by
  have : (fun x : ℝ ↦ exp (u * x * I) * (Icc a b).indicator (fun _ ↦ (1 : ℂ)) x) =
      (Icc a b).indicator fun x ↦ exp (u * I * x) := by
    funext x
    by_cases hx : x ∈ Icc a b
    · simp [hx, mul_right_comm]
    · simp [hx]
  rw [this, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

-- The interval case at a nonzero frequency.
example {a b u : ℝ} (hab : a ≤ b) (hu : u ≠ 0) :
    ∫ x : ℝ, exp (u * x * I) * (Icc a b).indicator (fun _ ↦ (1 : ℂ)) x =
      (exp (u * b * I) - exp (u * a * I)) / (I * u) := by
  rw [integral_exp_indicator hab]
  have hc : (u : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hu) I_ne_zero
  rw [integral_exp_mul_complex hc]
  congr 1
  · ring_nf
  · ring

-- Frequency zero: the length of the interval.
example : ∫ x : ℝ, exp ((0 : ℝ) * x * I) * (Icc (2 : ℝ) 5).indicator (fun _ ↦ (1 : ℂ)) x = 3 := by
  rw [integral_exp_indicator (by norm_num)]
  norm_num

-- Let $i$ be the imaginary unit. For $n,u\in\mathbb R$ with $n\ge0$ and $u\ne0$, the Fourier
-- transform at $u$ of the indicator of $[-n,n]$, with kernel $x\mapsto e^{iux}$, equals
-- $2\sin(nu)/u$.
example {n u : ℝ} (hn : 0 ≤ n) (hu : u ≠ 0) :
    ∫ x : ℝ, exp (u * x * I) * (Icc (-n) n).indicator (fun _ ↦ (1 : ℂ)) x =
      2 * Real.sin (n * u) / u := by
  rw [integral_exp_indicator (by linarith)]
  have hc : (u : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hu) I_ne_zero
  rw [integral_exp_mul_complex hc]
  have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu
  rw [div_eq_div_iff hc hu']
  push_cast
  rw [Complex.sin]
  ring_nf
  rw [I_sq]
  ring_nf

-- The Gaussian on the plane.
example {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    ‖∫ x : EuclideanSpace ℝ (Fin 2), exp (inner ℝ y x * I) * Real.exp (-‖x‖ ^ 2)‖ <
      ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-‖x‖ ^ 2) := by
  have hint : Integrable fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x‖ ^ 2) := by
    have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin 2))
      (b := 1) (by norm_num) 0 0).re
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [zero_mul, add_zero, RCLike.re_to_complex]
    rw [← ofReal_pow, show (-1 : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) = ((-‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      exp_ofReal_re]
  exact FourierTransformExercises.norm_fourier_lt_of_pos hint
    (ae_of_all _ fun x ↦ Real.exp_pos _) hy
