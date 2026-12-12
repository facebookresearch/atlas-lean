/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.CircularRegression

/-!
# Tests for circular regression loss

These examples apply `Cslib.Crypto.CircularRegression.circularRegression_spec` with one sample,
modulus two, coefficient one, secret one and concentration one. The noiseless sample is b = 3,
a representative outside [0, 2), so it wraps around the modulus. They exercise grid rotation,
strict likelihood ordering, the lower bound, both directions of the equality characterization and
noiseless attainment. A sample with error one shows that the noiseless hypothesis matters.

Further examples use the odd prime five with two samples of distinct coefficients three and two,
secret two and concentration one. They check noiseless attainment, strict likelihood ordering
between two integer candidates, and a failing case of the equality characterization where only
one of the two cosines differs from one.

Sources: K. Lauter, C. Yuanchen Li, K. Maughan, R. Newton, and M. Srivastava,
"Machine Learning for Modular Multiplication", Research Directions in Number Theory,
Association for Women in Mathematics Series 39, Springer, 2026,
https://doi.org/10.1007/978-3-032-11183-8_9, Section 2 (Definition 1, Sections 2.1–2.3,
Figure 1); arXiv:2402.19254v1, https://arxiv.org/abs/2402.19254v1, Section 2
(Definition 1, Sections 2.1–2.3, Figure 2.1).
-/

namespace CSLibExtTest.ComputerScience.CircularRegression

open Cslib.Crypto.CircularRegression

private lemma wrapped_congruence (_i : Fin 1) :
    Int.ModEq (2 : ℤ) (3 : ℤ) ((1 : ℤ) * 1 + 0) := by
  decide

private lemma wrapped_loss_zero :
    loss 2 (fun _ : Fin 1 => 1) (fun _ => 3) 0 = 1 := by
  have h : angle 2 3 = Real.pi + 2 * Real.pi := by
    unfold angle
    norm_num
    ring
  simp [loss, h, Real.cos_add_two_pi]

example : gridNormalizer 2 1 (angle 2 (-3)) = gridNormalizer 2 1 0 := by
  exact (circularRegression_spec 2 (by decide) (fun _ : Fin 1 => 1) (fun _ => 3)
    (fun _ => 0) 1 (by norm_num) wrapped_congruence 1 (by norm_num)).1 (-3)

example : loss 2 (fun _ : Fin 1 => 1) (fun _ => 3) 1 = -1 := by
  simpa using (circularRegression_spec 2 (by decide) (fun _ : Fin 1 => 1) (fun _ => 3)
    (fun _ => 0) 1 (by norm_num) wrapped_congruence 1 (by norm_num)).2.2.2.2
      (fun _ => rfl)

example : gridLikelihood 2 1 (fun _ : Fin 1 => 1) (fun _ => 3) 0 <
    gridLikelihood 2 1 (fun _ : Fin 1 => 1) (fun _ => 3) 1 := by
  have h := circularRegression_spec 2 (by decide) (fun _ : Fin 1 => 1) (fun _ => 3)
    (fun _ => 0) 1 (by norm_num) wrapped_congruence 1 (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one, Int.cast_one] at h
  have h₁ : loss 2 (fun _ : Fin 1 => 1) (fun _ => 3) 1 = -1 := by
    simpa using h.2.2.2.2 (fun _ => True.intro)
  apply lt_of_le_not_ge
  · exact (h.2.1 0 1).mpr (by norm_num [wrapped_loss_zero, h₁])
  · intro hle
    have hbad := (h.2.1 1 0).mp hle
    norm_num [wrapped_loss_zero, h₁] at hbad

example : -1 ≤ loss 2 (fun _ : Fin 1 => 1) (fun _ => 3) (1 / 2) := by
  simpa using (circularRegression_spec 2 (by decide) (fun _ : Fin 1 => 1) (fun _ => 3)
    (fun _ => 0) 1 (by norm_num) wrapped_congruence 1 (by norm_num)).2.2.1 (1 / 2)

example : ∀ _i : Fin 1,
    Real.cos (angle 2 (3 : ℤ) - (2 * Real.pi / (2 : ℝ)) * (1 : ℝ) * 1) = 1 := by
  have h := circularRegression_spec 2 (by decide) (fun _ : Fin 1 => 1) (fun _ => 3)
    (fun _ => 0) 1 (by norm_num) wrapped_congruence 1 (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one, Int.cast_one] at h
  exact (h.2.2.2.1 1).mp (h.2.2.2.2 (fun _ => True.intro))

example : loss 2 (fun _ : Fin 1 => 1) (fun _ => 3) 3 = -1 := by
  have h := circularRegression_spec 2 (by decide) (fun _ : Fin 1 => 1) (fun _ => 3)
    (fun _ => 0) 1 (by norm_num) wrapped_congruence 1 (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one, Int.cast_one] at h
  apply (h.2.2.2.1 3).mpr
  intro _i
  have hphase : angle 2 3 - (2 * Real.pi / (2 : ℝ)) * (1 : ℝ) * 3 = 0 := by
    unfold angle
    norm_num
    ring
  rw [hphase, Real.cos_zero]

example : ¬∀ _i : Fin 1,
    Real.cos (angle 2 (3 : ℤ) - (2 * Real.pi / (2 : ℝ)) * (1 : ℝ) * 0) = 1 := by
  have h := circularRegression_spec 2 (by decide) (fun _ : Fin 1 => 1) (fun _ => 3)
    (fun _ => 0) 1 (by norm_num) wrapped_congruence 1 (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one, Int.cast_one] at h
  intro hall
  have hbad := (h.2.2.2.1 0).mpr hall
  norm_num [wrapped_loss_zero] at hbad

example : loss 2 (fun _ : Fin 1 => 1) (fun _ => 0) 1 ≠ -1 := by
  have h := circularRegression_spec 2 (by decide) (fun _ : Fin 1 => 1) (fun _ => 0)
    (fun _ => 1) 1 (by norm_num) (fun _ => by decide) 1 (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_one, Int.cast_one] at h
  intro heq
  have hc := (h.2.2.2.1 1).mp heq 0
  norm_num [angle, Real.cos_neg, Real.cos_pi] at hc

private lemma five_congruence (i : Fin 2) :
    Int.ModEq (5 : ℤ) ((![6, 4] : Fin 2 → ℤ) i)
      ((![3, 2] : Fin 2 → ℤ) i * 2 + 0) := by
  fin_cases i <;> decide

private lemma noisy_five_congruence (i : Fin 2) :
    Int.ModEq (5 : ℤ) ((![6, 5] : Fin 2 → ℤ) i)
      ((![3, 2] : Fin 2 → ℤ) i * 2 + (![0, 1] : Fin 2 → ℤ) i) := by
  fin_cases i <;> decide

private lemma a5_zero : (![3, 2] : Fin 2 → ℤ) 0 = 3 := by simp

private lemma b5_zero : (![6, 4] : Fin 2 → ℤ) 0 = 6 := by simp

private lemma a5_one : (![3, 2] : Fin 2 → ℤ) 1 = 2 := by simp

private lemma b5noisy_one : (![6, 5] : Fin 2 → ℤ) 1 = 5 := by simp

private lemma cos_two_pi_div_five_ne_one : Real.cos (2 * Real.pi / 5) ≠ 1 := by
  have hpi := Real.pi_pos
  intro h
  rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)] at h
  linarith

example : gridNormalizer 5 1 (angle 5 7) = gridNormalizer 5 1 0 := by
  exact (circularRegression_spec 5 (by decide) ![3, 2] ![6, 4] (fun _ => 0) 2
    (by norm_num) five_congruence 1 (by norm_num)).1 7

example : loss 5 ![3, 2] ![6, 4] 2 = -2 := by
  simpa using (circularRegression_spec 5 (by decide) ![3, 2] ![6, 4] (fun _ => 0) 2
    (by norm_num) five_congruence 1 (by norm_num)).2.2.2.2 (fun _ => rfl)

example : gridLikelihood 5 1 ![3, 2] ![6, 4] 0 <
    gridLikelihood 5 1 ![3, 2] ![6, 4] 2 := by
  have h := circularRegression_spec 5 (by decide) ![3, 2] ![6, 4] (fun _ => 0) 2
    (by norm_num) five_congruence 1 (by norm_num)
  simp only [Nat.cast_ofNat] at h
  have hloss : loss 5 ![3, 2] ![6, 4] 2 = -2 := by
    simpa using h.2.2.2.2 (fun _ => True.intro)
  have hgt : (-2 : ℝ) < loss 5 ![3, 2] ![6, 4] 0 := by
    have hge : (-2 : ℝ) ≤ loss 5 ![3, 2] ![6, 4] 0 := by
      simpa using h.2.2.1 0
    have hne : loss 5 ![3, 2] ![6, 4] 0 ≠ -2 := by
      intro heq
      have h0 := (h.2.2.2.1 0).mp heq 0
      simp only [a5_zero, b5_zero, angle, Nat.cast_ofNat, Int.cast_ofNat, mul_zero,
        sub_zero] at h0
      have hphase : (2 : ℝ) * Real.pi * 6 / 5 = 2 * Real.pi / 5 + 2 * Real.pi := by
        ring
      rw [hphase, Real.cos_add_two_pi] at h0
      exact cos_two_pi_div_five_ne_one h0
    exact lt_of_le_of_ne hge (fun e => hne e.symm)
  apply lt_of_le_not_ge
  · apply (h.2.1 0 2).mpr
    have hge : (-2 : ℝ) ≤ loss 5 ![3, 2] ![6, 4] ((0 : ℤ) : ℝ) := by
      simpa using h.2.2.1 ((0 : ℤ) : ℝ)
    simpa [hloss] using hge
  · intro hle
    have hbad := (h.2.1 2 0).mp hle
    norm_num [hloss] at hbad
    linarith

example : Real.cos (angle 5 6 - (2 * Real.pi / (5 : ℝ)) * 3 * 2) = 1 := by
  have hphase : angle 5 6 - (2 * Real.pi / (5 : ℝ)) * 3 * 2 = 0 := by
    unfold angle
    norm_num
    ring
  rw [hphase, Real.cos_zero]

example : loss 5 ![3, 2] ![6, 5] 2 ≠ -2 := by
  have h := circularRegression_spec 5 (by decide) ![3, 2] ![6, 5] ![0, 1] 2
    (by norm_num) noisy_five_congruence 1 (by norm_num)
  simp only [Nat.cast_ofNat] at h
  intro heq
  have h1 := (h.2.2.2.1 2).mp heq 1
  simp only [a5_one, b5noisy_one, angle, Nat.cast_ofNat, Int.cast_ofNat] at h1
  have hphase : (2 : ℝ) * Real.pi * 5 / 5 - 2 * Real.pi / 5 * 2 * 2 =
      2 * Real.pi / 5 := by
    ring
  rw [hphase] at h1
  exact cos_two_pi_div_five_ne_one h1

end CSLibExtTest.ComputerScience.CircularRegression
