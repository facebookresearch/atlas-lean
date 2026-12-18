/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The product formula for sin (n x)

For `n > 0`, `sin (n x) = 2 ^ (n - 1) * ∏ j < n, sin (x + j π / n)`, written here as
`sin (n x) = (1 / 2) * ∏ j < n, 2 sin (x + j π / n)`. The proof factors `z ^ n - w ^ n` over the
`n`-th roots of unity with `z = e^{ix}`, `w = e^{-ix}`.

## Main results

* `Real.sin_nat_mul_eq_half_mul_prod`
-/

@[expose] public section

open Finset Real Complex Polynomial

private lemma poly_eval_factored (n : ℕ) (hn : 0 < n) (z w : ℂ) :
    z ^ n - w ^ n = ∏ j ∈ Finset.range n,
      (z - (Complex.exp (2 * ↑Real.pi * Complex.I / ↑(n : ℕ))) ^ j * w) := by
  have hn' : (n : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hζ := Complex.isPrimitiveRoot_exp n hn'
  have hpoly := X_pow_sub_C_eq_prod hζ hn (show w ^ n = w ^ n from rfl)
  have h := congr_arg (Polynomial.eval z) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
             Polynomial.eval_C, Polynomial.eval_prod] at h
  exact h

private lemma poly_eval_factored_neg (n : ℕ) (hn : 0 < n) (u v : ℂ) :
    ∏ j ∈ Finset.range n,
      ((Complex.exp (2 * ↑Real.pi * Complex.I / ↑(n : ℕ))) ^ j * u - v) =
    (-1) ^ n * (v ^ n - u ^ n) := by
  have h := poly_eval_factored n hn v u
  have h2 : ∏ j ∈ Finset.range n,
      ((Complex.exp (2 * ↑Real.pi * Complex.I / ↑(n : ℕ))) ^ j * u - v) =
    ∏ j ∈ Finset.range n,
      (-(v - (Complex.exp (2 * ↑Real.pi * Complex.I / ↑(n : ℕ))) ^ j * u)) := by
    apply Finset.prod_congr rfl; intro j _; ring
  rw [h2, Finset.prod_neg, Finset.card_range, h]

private lemma scalar_identity (n : ℕ) (hn : 0 < n) :
    -Complex.I ^ (n + 1) * Complex.exp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * Complex.I))) = 1 := by
  have hle : 1 ≤ n := hn
  have hI_pow : Complex.I ^ (n + 1) = Complex.exp (↑(n + 1) * (↑Real.pi / 2 * Complex.I)) := by
    conv_lhs => rw [show Complex.I = Complex.exp (↑Real.pi / 2 * Complex.I)
      from Complex.exp_pi_div_two_mul_I.symm]
    rw [← Complex.exp_nat_mul]
  rw [hI_pow]
  rw [show -Complex.exp (↑(n + 1) * (↑Real.pi / 2 * Complex.I)) *
    Complex.exp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * Complex.I))) =
    -(Complex.exp (↑(n + 1) * (↑Real.pi / 2 * Complex.I)) *
    Complex.exp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * Complex.I)))) from by ring]
  rw [← Complex.exp_add]
  have harith : ↑(n + 1) * (↑Real.pi / 2 * Complex.I) +
      -(↑(n - 1 : ℕ) * (↑Real.pi / 2 * Complex.I)) = ↑Real.pi * Complex.I := by
    have hnn : (↑(n - 1 : ℕ) : ℂ) = (↑n : ℂ) - 1 := by
      rw [Nat.cast_sub hle]; simp
    rw [hnn]; push_cast; ring
  rw [harith, Complex.exp_pi_mul_I]; ring

private lemma sum_range_cast_complex (n : ℕ) :
    ∑ j ∈ Finset.range n, (↑j : ℂ) = ↑n * (↑n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma exp_geom_prod (n : ℕ) (hn : 0 < n) :
    ∏ j ∈ Finset.range n, Complex.exp (-(↑j * (↑Real.pi / ↑n) * I)) =
    Complex.exp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * I))) := by
  rw [← Complex.exp_sum]
  congr 1
  have hle : 1 ≤ n := hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hnn : (↑(n - 1 : ℕ) : ℂ) = (↑n : ℂ) - 1 := by
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [hnn]
  have h1 : ∑ j ∈ Finset.range n, -(↑j * (↑Real.pi / ↑n) * I) =
    -(↑Real.pi / ↑n * I) * ∑ j ∈ Finset.range n, (↑j : ℂ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring
  rw [h1, sum_range_cast_complex]
  field_simp

private lemma sin_factor_eq (x : ℝ) (j : ℕ) (n : ℕ) :
    2 * Complex.sin ((↑x : ℂ) + ↑j * ↑Real.pi / ↑n) =
    -I * Complex.exp (-(↑j * (↑Real.pi / ↑n) * I)) *
      (Complex.exp (2 * ↑Real.pi * I / ↑n) ^ j * Complex.exp (↑x * I) - Complex.exp (-(↑x * I))) := by
  have h1 : (2 : ℂ) * Complex.sin ((↑x : ℂ) + ↑j * ↑Real.pi / ↑n) =
    (Complex.exp (-((↑x : ℂ) + ↑j * ↑Real.pi / ↑n) * I) -
     Complex.exp (((↑x : ℂ) + ↑j * ↑Real.pi / ↑n) * I)) * I := by
    change 2 * ((exp (-((↑x : ℂ) + ↑j * ↑Real.pi / ↑n) * I) - exp (((↑x : ℂ) + ↑j * ↑Real.pi / ↑n) * I)) * I / 2) = _
    ring
  rw [h1]
  have h2 : Complex.exp (-((↑x : ℂ) + ↑j * ↑Real.pi / ↑n) * I) =
    Complex.exp (-(↑x * I)) * Complex.exp (-(↑j * (↑Real.pi / ↑n) * I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h3 : Complex.exp (((↑x : ℂ) + ↑j * ↑Real.pi / ↑n) * I) =
    Complex.exp (↑x * I) * Complex.exp (↑j * (↑Real.pi / ↑n) * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h2, h3]
  have h4 : Complex.exp (↑j * (↑Real.pi / ↑n) * I) =
    Complex.exp (2 * ↑Real.pi * I / ↑n) ^ j * Complex.exp (-(↑j * (↑Real.pi / ↑n) * I)) := by
    rw [← Complex.exp_nat_mul]
    rw [← Complex.exp_add]
    congr 1; ring
  rw [h4]
  ring

private lemma I_pow_mul_exp (n : ℕ) (hn : 0 < n) :
    I ^ n * Complex.exp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * I))) = I := by
  have hscalar := scalar_identity n hn
  have h1 : I ^ (n + 1) * cexp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * I))) = -1 := by
    linear_combination -hscalar
  have h2 : I * (I ^ n * cexp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * I)))) = -1 := by
    linear_combination h1
  have h3 : I * (I ^ n * cexp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * I)))) = I * I := by
    rw [h2, Complex.I_mul_I]
  exact mul_left_cancel₀ Complex.I_ne_zero h3

namespace Real

/-- For `n > 0`, `sin (n * x) = (1 / 2) * ∏ j ∈ range n, 2 * sin (x + j * π / n)`. -/
theorem sin_nat_mul_eq_half_mul_prod (n : ℕ) (hn : 0 < n) (x : ℝ) :
    Real.sin ((n : ℝ) * x) =
      (1 / 2 : ℝ) * ∏ j ∈ Finset.range n,
        (2 * Real.sin (x + (j : ℝ) * Real.pi / (n : ℝ))) := by
  apply Complex.ofReal_injective
  push_cast
  suffices h : ∏ j ∈ Finset.range n, (2 * Complex.sin ((↑x : ℂ) + ↑j * ↑Real.pi / ↑n)) =
    2 * Complex.sin (↑n * ↑x) by
    rw [h]; ring
  conv_lhs =>
    apply_congr
    · rfl
    · rw [sin_factor_eq x _ n]
  have hfactor : ∀ j ∈ Finset.range n,
    -I * Complex.exp (-(↑j * (↑Real.pi / ↑n) * I)) *
      (Complex.exp (2 * ↑Real.pi * I / ↑n) ^ j * Complex.exp (↑x * I) - Complex.exp (-(↑x * I))) =
    (-I) * (Complex.exp (-(↑j * (↑Real.pi / ↑n) * I)) *
      (Complex.exp (2 * ↑Real.pi * I / ↑n) ^ j * Complex.exp (↑x * I) - Complex.exp (-(↑x * I)))) := by
    intros; ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, Finset.prod_mul_distrib,
      exp_geom_prod n hn, poly_eval_factored_neg n hn,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have harg1 : (↑n : ℂ) * -(↑x * I) = -(↑n * ↑x) * I := by ring
  have harg2 : (↑n : ℂ) * (↑x * I) = ↑n * ↑x * I := by ring
  rw [harg1, harg2]
  change (-I) ^ n * (cexp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * I))) *
      ((-1) ^ n * (cexp (-(↑n * ↑x) * I) - cexp (↑n * ↑x * I)))) =
    2 * ((cexp (-(↑n * ↑x) * I) - cexp (↑n * ↑x * I)) * I / 2)
  have hI := I_pow_mul_exp n hn
  have hneg : (-I : ℂ) ^ n * (-1 : ℂ) ^ n = I ^ n := by
    rw [← mul_pow]; norm_num
  have goal_eq :
      (-I) ^ n * (cexp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * I))) *
        ((-1) ^ n * (cexp (-(↑n * ↑x) * I) - cexp (↑n * ↑x * I)))) =
    (cexp (-(↑n * ↑x) * I) - cexp (↑n * ↑x * I)) * I := by
    have h1 :
        (-I) ^ n * (cexp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * I))) *
          ((-1) ^ n * (cexp (-(↑n * ↑x) * I) - cexp (↑n * ↑x * I)))) =
        ((-I) ^ n * (-1) ^ n) * cexp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * I))) *
          (cexp (-(↑n * ↑x) * I) - cexp (↑n * ↑x * I)) := by ring
    rw [h1, hneg]
    have h2 : I ^ n * cexp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * I))) * (cexp (-(↑n * ↑x) * I) - cexp (↑n * ↑x * I)) =
      (I ^ n * cexp (-(↑(n - 1 : ℕ) * (↑Real.pi / 2 * I)))) * (cexp (-(↑n * ↑x) * I) - cexp (↑n * ↑x * I)) := by ring
    rw [h2, hI]; ring
  linear_combination goal_eq

end Real
