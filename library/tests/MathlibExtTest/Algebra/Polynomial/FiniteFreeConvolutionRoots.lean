/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.FiniteFreeConvolutionRoots

/-! # Tests for roots of finite free additive convolution -/

open Polynomial

private lemma realRooted_linear (a : ℝ) : (X - C (a : ℂ)).IsRealRooted := by
  intro z hz
  have hz' : z = (a : ℂ) := by simpa using hz
  simp [hz']

private lemma realRooted_power (a : ℝ) (n : ℕ) : ((X - C (a : ℂ)) ^ n).IsRealRooted := by
  intro z hz
  have h := (mem_roots (pow_ne_zero n (X_sub_C_ne_zero (a : ℂ)))).mp hz
  have hz' : z - (a : ℂ) = 0 := by
    exact eq_zero_of_pow_eq_zero (by simpa using h : (z - (a : ℂ)) ^ n = 0)
  simp [sub_eq_zero.mp hz']

private lemma maxRealRoot_linear (a : ℝ) : (X - C (a : ℂ)).maxRealRoot = a := by
  simp [maxRealRoot, roots_X_sub_C]

private lemma transform_linear (α a : ℝ) :
    finiteFreeRootTransform α (X - C (a : ℂ)) = X - C ((a + α : ℝ) : ℂ) := by
  simp [finiteFreeRootTransform, derivative_sub, Complex.ofReal_add, map_add, sub_sub]

private lemma linear_convolution :
    finiteFreeAdditiveConvolution 1 (X - C (2 : ℂ)) (X - C (-3 : ℂ)) = X - C (-1 : ℂ) := by
  have h : C (3 : ℂ) - C (2 : ℂ) = (1 : ℂ[X]) := by
    rw [← map_sub]
    norm_num
  rw [finiteFreeAdditiveConvolution_eq_sum_derivative (natDegree_X_sub_C _).le]
  norm_num [Finset.sum_range_succ, coeff_X, coeff_C, Function.iterate_succ_apply', derivative_sub]
  calc
    (X : ℂ[X]) - C 2 + C 3 = X + (C 3 - C 2) := by ring
    _ = X + 1 := by rw [h]

-- Negative real roots are not clipped at zero; here the transform bound is an equality.
example : maxRealRoot (finiteFreeRootTransform 1
    (finiteFreeAdditiveConvolution 1 (X - C ((2 : ℝ) : ℂ)) (X - C ((-3 : ℝ) : ℂ)))) + 1 =
    maxRealRoot (finiteFreeRootTransform 1 (X - C ((2 : ℝ) : ℂ))) +
    maxRealRoot (finiteFreeRootTransform 1 (X - C ((-3 : ℝ) : ℂ))) := by
  have h : finiteFreeAdditiveConvolution 1 (X - C ((2 : ℝ) : ℂ)) (X - C ((-3 : ℝ) : ℂ)) =
      X - C ((-1 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one]
      using linear_convolution
  rw [h]
  simp only [transform_linear, maxRealRoot_linear]
  norm_num

-- Exercise the theorem's interface in degree one as well.
example : maxRealRoot (finiteFreeRootTransform 1
    (finiteFreeAdditiveConvolution 1 (X - C ((2 : ℝ) : ℂ)) (X - C ((-3 : ℝ) : ℂ)))) + 1 ≤
    maxRealRoot (finiteFreeRootTransform 1 (X - C ((2 : ℝ) : ℂ))) +
    maxRealRoot (finiteFreeRootTransform 1 (X - C ((-3 : ℝ) : ℂ))) := by
  simpa using maxRealRoot_finiteFreeRootTransform_finiteFreeAdditiveConvolution_le
    (n := 1) (α := 1) (by norm_num) (by norm_num) (realRooted_linear 2) (realRooted_linear (-3))
    (monic_X_sub_C _) (monic_X_sub_C _) (natDegree_X_sub_C _) (natDegree_X_sub_C _)

private noncomputable def quad : ℂ[X] := X ^ 2 - 1

private lemma quad_factored : quad = (X - C (1 : ℂ)) * (X - C (-1 : ℂ)) := by
  simp only [quad, map_one, map_neg, sub_neg_eq_add]
  ring

private lemma quad_realRooted : quad.IsRealRooted := by
  intro z hz
  rw [quad_factored, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    Multiset.mem_add, roots_X_sub_C, roots_X_sub_C, Multiset.mem_singleton,
    Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp

private lemma quad_degree : quad.natDegree = 2 := by
  rw [quad_factored, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    natDegree_X_sub_C, natDegree_X_sub_C]

private lemma quad_monic : quad.Monic := by
  rw [quad_factored]
  exact (monic_X_sub_C _).mul (monic_X_sub_C _)

-- The convolution uses finite-free factorial weights, not ordinary coefficient multiplication.
example : finiteFreeAdditiveConvolution 2 quad quad = X ^ 2 - C (2 : ℂ) := by
  have h₂ : quad.coeff 2 = 1 := by
    rw [← quad_degree, coeff_natDegree]
    exact quad_monic
  have h₁ : quad.coeff 1 = 0 := by
    norm_num only [quad, coeff_sub, coeff_X_pow, coeff_one, reduceCtorEq, ite_false, sub_zero]
  have h₀ : quad.coeff 0 = -1 := by
    norm_num only [quad, coeff_sub, coeff_X_pow, coeff_one, reduceCtorEq, ite_false,
      ite_true, zero_sub]
  have hd : quad.derivative = C (2 : ℂ) * X := by
    simp [quad, derivative_pow]
  have hdd : quad.derivative.derivative = C (2 : ℂ) := by rw [hd, derivative_C_mul_X]
  rw [finiteFreeAdditiveConvolution_eq_sum_derivative quad_degree.le]
  norm_num [Finset.sum_range_succ, Function.iterate_succ_apply', h₀, h₁, h₂, hdd, ← map_mul]
  simp [quad]
  rw [C_ofNat]
  ring

example : (finiteFreeAdditiveConvolution 2 quad quad).IsRealRooted :=
  quad_realRooted.finiteFreeAdditiveConvolution quad_realRooted quad_monic quad_monic
    quad_degree quad_degree

example : maxRealRoot (finiteFreeRootTransform 1 (finiteFreeAdditiveConvolution 2 quad quad)) + 2 ≤
    maxRealRoot (finiteFreeRootTransform 1 quad) +
      maxRealRoot (finiteFreeRootTransform 1 quad) := by
  simpa only [Nat.cast_ofNat, mul_one] using
    maxRealRoot_finiteFreeRootTransform_finiteFreeAdditiveConvolution_le
      (by norm_num) (by norm_num)
      quad_realRooted quad_realRooted quad_monic quad_monic quad_degree quad_degree (α := 1)

-- Both inputs have triple roots; no simplicity or strict interlacing hypothesis is needed.
example : maxRealRoot (finiteFreeRootTransform 1
    (finiteFreeAdditiveConvolution 3 ((X - C (2 : ℂ)) ^ 3) ((X - C (3 : ℂ)) ^ 3))) + 3 ≤
    maxRealRoot (finiteFreeRootTransform 1 ((X - C (2 : ℂ)) ^ 3)) +
    maxRealRoot (finiteFreeRootTransform 1 ((X - C (3 : ℂ)) ^ 3)) := by
  simpa using maxRealRoot_finiteFreeRootTransform_finiteFreeAdditiveConvolution_le
    (n := 3) (α := 1) (p := (X - C (2 : ℂ)) ^ 3) (q := (X - C (3 : ℂ)) ^ 3)
    (by norm_num) (by norm_num) (realRooted_power 2 3) (realRooted_power 3 3)
    ((monic_X_sub_C _).pow _) ((monic_X_sub_C _).pow _) (by simp [natDegree_pow])
    (by simp [natDegree_pow])
