/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.RampForcingSineSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the sine series of ramp forcing

Instances of `MathlibExt.Analysis.Fourier.rampForcing_sineSeries`:

* for every solution, the first sine coefficient is $2/(\pi(2 - \pi^2))$;
* the solution $u(t) = t/2 - \sin(\sqrt2 t)/(2\sin\sqrt2)$ satisfies the hypotheses, its sine
  series at $t = 1/2$ converges in order to $u(1/2)$, and its second sine coefficient is
  $-1/(\pi(2 - 4\pi^2))$;
* for every solution, the third sine coefficient is $2/(3\pi(2 - 9\pi^2))$.
-/

open Real Set MathlibExt.Analysis.Fourier MathlibExt.Analysis.Series.RiemannRearrangementWanted

/-- For every solution, the first sine coefficient is $2/(\pi(2 - \pi^2))$. -/
example {u : ℝ → ℝ} (hc : ContinuousOn u (Icc 0 1)) (hd : DifferentiableOn ℝ u (Ioo 0 1))
    (hd2 : DifferentiableOn ℝ (deriv u) (Ioo 0 1))
    (hode : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (deriv u) t + 2 * u t = t) (h0 : u 0 = 0)
    (h1 : u 1 = 0) :
    2 * ∫ t in (0 : ℝ)..1, u t * Real.sin (π * t) = 2 / (π * (2 - π ^ 2)) := by
  have h := (rampForcing_sineSeries hc hd hd2 hode h0 h1).1 1 le_rfl
  norm_num at h
  exact h

/-- The solution $u(t) = t/2 - \sin(\sqrt2 t)/(2\sin\sqrt2)$ satisfies the hypotheses; its sine
series at $t = 1/2$ converges in order to $u(1/2)$, and its second sine coefficient is
$-1/(\pi(2 - 4\pi^2))$. -/
example : OrderedHasSum (fun n : ℕ =>
      2 * (-1) ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) * π * (2 - ((n + 1 : ℕ) : ℝ) ^ 2 * π ^ 2)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * π * (1 / 2)))
      (1 / 4 - Real.sin (√2 / 2) / (2 * Real.sin √2)) ∧
    2 * ∫ t in (0 : ℝ)..1, (t / 2 - Real.sin (√2 * t) / (2 * Real.sin √2)) *
      Real.sin (2 * π * t) = -1 / (π * (2 - 4 * π ^ 2)) := by
  set u : ℝ → ℝ := fun t => t / 2 - Real.sin (√2 * t) / (2 * Real.sin √2) with hu
  have hyps : ContinuousOn u (Icc 0 1) ∧ DifferentiableOn ℝ u (Ioo 0 1) ∧
      DifferentiableOn ℝ (deriv u) (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, deriv (deriv u) t + 2 * u t = t) ∧ u 0 = 0 ∧ u 1 = 0 := by
    have hs : Real.sin √2 ≠ 0 := by
      have h2 : √2 < π := by
        have : √2 < 2 := by
          rw [show (2 : ℝ) = √4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith [Real.pi_gt_three]
      exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) h2).ne'
    have hsin : ∀ c t : ℝ, HasDerivAt (fun t => Real.sin (c * t)) (c * Real.cos (c * t)) t := by
      intro c t
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).sin
    have hcos : ∀ c t : ℝ, HasDerivAt (fun t => Real.cos (c * t)) (-(c * Real.sin (c * t))) t := by
      intro c t
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).cos
    have hu1 : ∀ t, HasDerivAt u (1 / 2 - √2 * Real.cos (√2 * t) / (2 * Real.sin √2)) t := by
      intro t
      have := ((hasDerivAt_id t).div_const 2).fun_sub ((hsin √2 t).div_const (2 * Real.sin √2))
      simpa [u] using this
    have hdu : deriv u = fun t => 1 / 2 - √2 * Real.cos (√2 * t) / (2 * Real.sin √2) :=
      funext fun t => (hu1 t).deriv
    have hu2 : ∀ t, HasDerivAt (deriv u) (2 * Real.sin (√2 * t) / (2 * Real.sin √2)) t := by
      intro t
      rw [hdu]
      have := (((hcos √2 t).const_mul √2).div_const (2 * Real.sin √2)).const_sub (1 / 2)
      convert this using 1
      rw [show √2 * -(√2 * Real.sin (√2 * t)) = -(√2 ^ 2 * Real.sin (√2 * t)) by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    refine ⟨by fun_prop, fun t _ => (hu1 t).differentiableAt.differentiableWithinAt,
      fun t _ => (hu2 t).differentiableAt.differentiableWithinAt, fun t _ => ?_, by simp [u], ?_⟩
    · rw [(hu2 t).deriv]
      simp only [u]
      field_simp
      ring
    · simp only [u, mul_one]
      field_simp
      ring
  obtain ⟨hc, hd, hd2, hode, h0, h1⟩ := hyps
  refine ⟨?_, ?_⟩
  · have h := (rampForcing_sineSeries hc hd hd2 hode h0 h1).2 (1 / 2) ⟨by norm_num, by norm_num⟩
    convert h using 1
    simp only [hu]
    rw [show √2 * (1 / 2) = √2 / 2 by ring]
    norm_num
  · have h := (rampForcing_sineSeries hc hd hd2 hode h0 h1).1 2 (by norm_num)
    norm_num at h
    rw [h]
    have : π * (2 - 4 * π ^ 2) ≠ 0 := by
      have : 2 - 4 * π ^ 2 < 0 := by nlinarith [Real.pi_gt_three]
      exact mul_ne_zero Real.pi_ne_zero this.ne
    field_simp

/-- For every solution, the third sine coefficient is $2/(3\pi(2 - 9\pi^2))$. -/
example {u : ℝ → ℝ} (hc : ContinuousOn u (Icc 0 1)) (hd : DifferentiableOn ℝ u (Ioo 0 1))
    (hd2 : DifferentiableOn ℝ (deriv u) (Ioo 0 1))
    (hode : ∀ t ∈ Ioo (0 : ℝ) 1, deriv (deriv u) t + 2 * u t = t) (h0 : u 0 = 0)
    (h1 : u 1 = 0) :
    2 * ∫ t in (0 : ℝ)..1, u t * Real.sin (3 * π * t) = 2 / (3 * π * (2 - 9 * π ^ 2)) := by
  have h := (rampForcing_sineSeries hc hd hd2 hode h0 h1).1 3 (by norm_num)
  norm_num at h
  exact h
