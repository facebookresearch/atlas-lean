/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.LaplaceSignZeros
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Real MeasureTheory intervalIntegral

-- Jiří Lebl, Basic Analysis I, v6.3, §5.2, Exercise 5.2.7, p. 198. Equal integrals on a
-- nondegenerate interval force the two continuous functions to agree at some point.
example {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (h : (∫ x in a..b, f x) = ∫ x in a..b, g x) :
    ∃ x ∈ Icc a b, f x = g x := by
  rw [← uIcc_of_le hab.le] at hf hg
  obtain ⟨x, hx, he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg (hf.sub hg)
    (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) (fun _ _ => zero_le_one)
  simp only [Pi.sub_apply, mul_one, integral_sub hf.intervalIntegrable hg.intervalIntegrable,
    h, sub_self, intervalIntegral.integral_const, smul_eq_mul] at he
  exact ⟨x, uIcc_of_le hab.le ▸ hx,
    sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right (by linarith))⟩

-- No sign factors: a nonnegative density that is positive somewhere has no real transform zero.
example (s : ℝ) : (∫ x in (0 : ℝ)..1, x ^ 2 * exp (s*x)) ≠ 0 := by
  obtain ⟨Z,hcard,hZ⟩ := exists_finset_laplace_zeros_of_sign zero_lt_one
    (f := fun x : ℝ => x^2) (by fun_prop) [] (fun x _ => by simp [sq_nonneg])
    ⟨1, by norm_num, by norm_num⟩
  have hz : Z = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
  intro h; have hm := (hZ s).mpr h; simp [hz] at hm

-- Two sign factors allow two zeros at most: the quadratic density changes sign twice.
example : ∃ Z : Finset ℝ, Z.card ≤ 2 ∧ ∀ s, s ∈ Z ↔
    (∫ x in (-2 : ℝ)..2, (x^2 - 1) * exp (s*x)) = 0 := by
  apply exists_finset_laplace_zeros_of_sign (by norm_num) (by fun_prop) [-1, 1]
  · intro x _; simp; nlinarith [sq_nonneg (x^2-1)]
  · exact ⟨0, by norm_num, by norm_num⟩

-- A crossing at a nonzero rate: the exponential tilt cancels exactly at s=2.
example : let L (s : ℝ) := ∫ x in (-1 : ℝ)..1, (x * exp (-(2*x))) * exp (s*x)
    0 < deriv L 2 ∧ ∀ s : ℝ, (L s < 0 ↔ s < 2) ∧ (0 < L s ↔ 2 < s) := by
  apply laplace_simple_crossing (c := 0) (by norm_num) (by fun_prop)
  · intro x _; simp only [sub_zero, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg x) (exp_pos _).le
  · exact ⟨1, by norm_num, by simp [exp_pos]⟩
  · simp_rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    norm_num [integral_id]

-- The strict sign witness cannot be dropped: the zero density has every rate as a zero.
example (Z : Finset ℝ) : ¬ ∀ s : ℝ, s ∈ Z ↔ (∫ x in (0 : ℝ)..1, (0 : ℝ) * exp (s*x)) = 0 := by
  intro h; obtain ⟨s,hs⟩ := Z.exists_notMem; exact hs ((h s).mpr (by simp))
