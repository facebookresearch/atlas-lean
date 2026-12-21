/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Series.RationalPoleDisk
import MathlibExt.Analysis.Analytic.ReciprocalQuadratic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NormNum

open Finset Filter Complex Polynomial
open scoped Topology

-- Jiří Lebl, Basic Analysis II, v6.3, §11.3, Exercise 11.3.2(a,b), p. 161.
-- Reuse the existing expansion at every real center and its exact radius at the origin.
example : let A (c : ℝ) :=
      FormalMultilinearSeries.ofScalars ℝ (fun n => (((-1 : ℂ)^n) * ((c : ℂ) - I)⁻¹ ^ (n + 1)).im)
    (∀ c : ℝ, HasFPowerSeriesAt (fun x : ℝ => (1 + x^2)⁻¹) (A c) c) ∧ (A 0).radius = 1 := by
  intro A
  have h (c : ℝ) := (Real.hasFPowerSeriesOnBall_inv_one_add_sq c).hasFPowerSeriesAt
  exact ⟨h, Real.radius_eq_one_of_hasFPowerSeriesAt_inv_one_add_sq (h 0)⟩

-- A nonconstant numerator and a repeated pole. The term test and the partial-sum test
-- both detect the full unit circle, including points where the quotient has a finite value.
private noncomputable def Q : ℂ[X] := (1 - X)^2
private noncomputable def S : PowerSeries ℂ := (Q : PowerSeries ℂ)⁻¹ * PowerSeries.X

private lemma coprimeXQ : IsCoprime X Q := ⟨2 - X, 1, by unfold Q; ring⟩

private lemma mul_S : (Q : PowerSeries ℂ) * S = (X : ℂ[X]) := by
  have h : PowerSeries.constantCoeff (Q : PowerSeries ℂ) ≠ 0 := by simp [Q]
  rw [S, ← mul_assoc, PowerSeries.mul_inv_cancel _ h, one_mul, coe_X]

private lemma strict_disk (z : ℂ) : (∀ w, Q.IsRoot w → ‖z‖ < ‖w‖) ↔ ‖z‖ < 1 := by
  constructor
  · intro h; simpa using h 1 (by simp [Q, Polynomial.IsRoot])
  · intro hz w hw
    have hp : (1 - w)^2 = 0 := by simpa only [Q, Polynomial.IsRoot, eval_pow, eval_sub,
      eval_one, eval_X] using hw
    have he : w = 1 := (sub_eq_zero.mp (by_contra fun hn => pow_ne_zero 2 hn hp)).symm
    simpa [he] using hz

example (z : ℂ) : Tendsto (fun n => PowerSeries.coeff n S * z ^ n) atTop (𝓝 0) ↔ ‖z‖ < 1 :=
  (PowerSeries.rational_terms_tendsto_zero_iff coprimeXQ mul_S z).trans (strict_disk z)

example (z L : ℂ) : Tendsto (fun N => ∑ n ∈ range N, PowerSeries.coeff n S * z ^ n)
    atTop (𝓝 L) ↔ ‖z‖ < 1 ∧ L = z / (1 - z)^2 := by
  rw [PowerSeries.rational_partial_sums_iff coprimeXQ mul_S, strict_disk]; simp [Q]

example : Q.eval (-1) ≠ 0 ∧ ¬ ∃ L : ℂ,
    Tendsto (fun N => ∑ n ∈ range N, PowerSeries.coeff n S * (-1 : ℂ)^n) atTop (𝓝 L) := by
  refine ⟨by norm_num [Q], ?_⟩; rintro ⟨L, h⟩
  have hr := ((PowerSeries.rational_partial_sums_iff coprimeXQ mul_S _ L).mp h).1
  have he := (strict_disk (-1)).mp hr
  simp at he

-- An unreduced denominator may give a spurious pole: (1−X)/(1−X) has the constant series
-- 1 and converges even at 1. Use denominator 1 in the convergence theorem.
example : let q : ℂ[X] := 1 - X
    q.IsRoot 1 ∧ (q : PowerSeries ℂ) * 1 = q ∧
      Tendsto (fun N => ∑ n ∈ range N, PowerSeries.coeff n (1 : PowerSeries ℂ) * (1 : ℂ)^n)
        atTop (𝓝 1) := by
  intro q
  refine ⟨by simp [q, Polynomial.IsRoot], mul_one _, ?_⟩
  apply (PowerSeries.rational_partial_sums_iff (p := (1 : ℂ[X])) (q := 1)
    isCoprime_one_left (by simp) 1 1).mpr
  simp [Polynomial.IsRoot]
