/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.FiniteAdditiveConvolution
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Tactic.NormNum

namespace MathlibExt.Algebra.FiniteAdditiveConvolutionWanted

open Polynomial

-- The degree-2 formula: the constant coefficient has the cross term `a₁ b₁ / 2`.
example : finiteAdditiveConvolution 2 (X ^ 2 + C (2 : ℚ) * X + C 3) (X ^ 2 + C 4 * X + C 7) =
    X ^ 2 + C 6 * X + C 14 := by
  rw [finiteAdditiveConvolution_two]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  norm_num

-- Coefficients above `X ^ n` are not used: in degree 1, `x²` acts as `0`.
example : finiteAdditiveConvolution 1 (X ^ 2 : ℚ[X]) (X ^ 2 + C 3) = 0 := by
  simp [finiteAdditiveConvolution, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, coeff_X_pow, coeff_C]

-- The definition agrees with `Polynomial.finiteFreeAdditiveConvolution`, in any degree.
example (p q : ℚ[X]) :
    finiteAdditiveConvolution 3 p q = finiteFreeAdditiveConvolution 3 p q :=
  finiteAdditiveConvolution_eq_finiteFreeAdditiveConvolution 3 p q

private theorem roots_X_sq_sub_C (c : ℝ) (hc : 0 ≤ c) :
    (X ^ 2 - C c : ℝ[X]).roots = {√c, -√c} := by
  have h : (X ^ 2 - C c : ℝ[X]) = (X - C √c) * (X - C (-√c)) := by
    rw [show X ^ 2 - C c = X ^ 2 - C (√c * √c) by rw [Real.mul_self_sqrt hc]]
    simp only [map_neg, map_mul]
    ring
  rw [h, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C]
  rfl

private theorem roots_X_sq_add_C_one : (X ^ 2 + C 1 : ℝ[X]).roots = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  have h := (mem_roots'.mp hx).2
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at h
  nlinarith [sq_nonneg x]

private theorem not_nodup_roots_X_sq : ¬ (X ^ 2 : ℝ[X]).roots.Nodup := by
  rw [roots_X_pow, two_nsmul, Multiset.singleton_add]
  simp

-- Distinct roots `±1`: `Φ(x² - 1) = 2 / 2² = 1 / 2`, so `1 / Φ = 2`.
example : 1 / Phi (X ^ 2 - C 1) = 2 := by
  rw [one_div_Phi_eq_of_roots_eq (roots_X_sq_sub_C 1 zero_le_one)]
  norm_num

-- The zero polynomial counts as having no roots, so `Φ(0) = 0`.
example : Phi 0 = 0 := by
  simp [Phi]

-- A double root gives `Φ = ∞`.
private theorem Phi_X_sq : Phi (X ^ 2) = ⊤ := by
  simp only [Phi, not_nodup_roots_X_sq, ↓reduceIte]

-- No real roots: the sum is empty, so `Φ(x² + 1) = 0`.
private theorem Phi_X_sq_add_C_one : Phi (X ^ 2 + C 1) = 0 := by
  rw [Phi, roots_X_sq_add_C_one]
  simp

private theorem monic_X_sq_sub_C (c : ℝ) : (X ^ 2 - C c).Monic :=
  monic_X_pow_sub_C c two_ne_zero

private theorem degree_X_sq_sub_C (c : ℝ) : (X ^ 2 - C c).degree = ((2 : ℕ) : WithBot ℕ) :=
  degree_X_pow_sub_C two_pos c

private theorem card_roots_X_sq_sub_C (c : ℝ) (hc : 0 ≤ c) : (X ^ 2 - C c).roots.card = 2 := by
  rw [roots_X_sq_sub_C c hc]
  rfl

-- The theorem: `x² - 1` and `x² - 4`, with `1 / Φ` equal to `2` and `8`, convolve to `x² - 5`.
example : 1 / Phi (X ^ 2 - C 1) + 1 / Phi (X ^ 2 - C 4) ≤
    1 / Phi (finiteAdditiveConvolution 2 (X ^ 2 - C 1) (X ^ 2 - C 4)) :=
  fourPropTwo_holds _ _ (degree_X_sq_sub_C 1) (card_roots_X_sq_sub_C 1 zero_le_one)
    (degree_X_sq_sub_C 4) (card_roots_X_sq_sub_C 4 (by norm_num)) (monic_X_sq_sub_C 1)
    (monic_X_sq_sub_C 4)

-- In degree 2 the inequality is an equality: `1 / Φ(x² - 5) = 2 + 8`.
example : 1 / Phi (finiteAdditiveConvolution 2 (X ^ 2 - C 1) (X ^ 2 - C 4)) = 10 := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [one_div_Phi_finiteAdditiveConvolution_two (monic_X_sq_sub_C 1)
      (natDegree_eq_of_degree_eq_some (degree_X_sq_sub_C 1)) (card_roots_X_sq_sub_C 1 zero_le_one)
      (monic_X_sq_sub_C 4) (natDegree_eq_of_degree_eq_some (degree_X_sq_sub_C 4))
      (card_roots_X_sq_sub_C 4 (by norm_num)),
    one_div_Phi_eq_of_roots_eq (roots_X_sq_sub_C 1 zero_le_one),
    one_div_Phi_eq_of_roots_eq (roots_X_sq_sub_C 4 (by norm_num)), Real.sqrt_one, h4,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

-- Real roots are needed: `x² + 1` has none, so `1 / Φ(x² + 1) = ∞`, while
-- `(x² + 1) ⊞₂ (x² - 1) = x²` has a double root, so `1 / Φ` of it is `0`.
example : ¬ (1 / Phi (X ^ 2 + C 1) + 1 / Phi (X ^ 2 - C 1) ≤
    1 / Phi (finiteAdditiveConvolution 2 (X ^ 2 + C 1) (X ^ 2 - C 1))) := by
  have hconv : finiteAdditiveConvolution 2 (X ^ 2 + C (1 : ℝ)) (X ^ 2 - C 1) = X ^ 2 := by
    rw [finiteAdditiveConvolution_two]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C]
    norm_num
  rw [hconv, Phi_X_sq, Phi_X_sq_add_C_one]
  simp

-- The degree-3 formula, with the weights `2 / 3` and `1 / 3`: convolving with `(x + 1)³` moves
-- the roots `-1, 0, 1` of `x³ - x` to `-2, -1, 0`.
example : finiteAdditiveConvolution 3 (X ^ 3 + C (3 : ℚ) * X ^ 2 + C 3 * X + C 1) (X ^ 3 - X) =
    X ^ 3 + C 3 * X ^ 2 + C 2 * X := by
  rw [finiteAdditiveConvolution_three]
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  norm_num

private theorem roots_three (a b c : ℝ) :
    ((X - C a) * (X - C b) * (X - C c)).roots = {a, b, c} := by
  rw [roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b))
    (X_sub_C_ne_zero c)), roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)),
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  rfl

private theorem monic_three (a b c : ℝ) : ((X - C a) * (X - C b) * (X - C c)).Monic :=
  ((monic_X_sub_C a).mul (monic_X_sub_C b)).mul (monic_X_sub_C c)

private theorem degree_three (a b c : ℝ) :
    ((X - C a) * (X - C b) * (X - C c)).degree = ((3 : ℕ) : WithBot ℕ) := by
  rw [degree_mul, degree_mul, degree_X_sub_C, degree_X_sub_C, degree_X_sub_C]
  rfl

-- Distinct roots `-1, 0, 1`: `Φ(x³ - x) = 9 / 4 + 0 + 9 / 4`, so `1 / Φ = 2 / 9`.
example : 1 / Phi ((X - C (-1)) * (X - C 0) * (X - C 1)) = ENNReal.ofReal (2 / 9) := by
  rw [one_div_Phi_eq_of_roots_eq_three (roots_three _ _ _)]
  norm_num

-- A double root gives `Φ = ∞`.
example : Phi ((X - C 0) * (X - C 0) * (X - C 1)) = ⊤ := by
  have hnd : ¬ ({0, 0, 1} : Multiset ℝ).Nodup := by simp
  rw [Phi, roots_three]
  simp only [hnd, ↓reduceIte]

-- The theorem, for the roots `-1, 0, 1` and `-3, 1, 2`.
example : 1 / Phi ((X - C (-1)) * (X - C 0) * (X - C 1)) +
    1 / Phi ((X - C (-3)) * (X - C 1) * (X - C 2)) ≤
    1 / Phi (finiteAdditiveConvolution 3 ((X - C (-1)) * (X - C 0) * (X - C 1))
      ((X - C (-3)) * (X - C 1) * (X - C 2))) :=
  fourPropThree_holds _ _ (degree_three _ _ _) (by rw [roots_three]; rfl) (degree_three _ _ _)
    (by rw [roots_three]; rfl) (monic_three _ _ _) (monic_three _ _ _)

-- Real roots are needed: `x³ + x` has only the real root `0`, so `1 / Φ(x³ + x) = ∞`, while
-- `(x³ + x) ⊞₃ (x³ - x) = x³` has a triple root, so `1 / Φ` of it is `0`.
example : ¬ (1 / Phi (X ^ 3 + X) + 1 / Phi (X ^ 3 - X) ≤
    1 / Phi (finiteAdditiveConvolution 3 (X ^ 3 + X) (X ^ 3 - X))) := by
  have hroots : (X ^ 3 + X : ℝ[X]).roots = {0} := by
    rw [show (X ^ 3 + X : ℝ[X]) = X * (X ^ 2 + C 1) by rw [map_one]; ring,
      roots_mul (mul_ne_zero X_ne_zero (by
        intro h
        have := congrArg (eval 0) h
        simp at this)), roots_X, roots_X_sq_add_C_one, add_zero]
  have hconv : finiteAdditiveConvolution 3 (X ^ 3 + X : ℝ[X]) (X ^ 3 - X) = X ^ 3 := by
    rw [finiteAdditiveConvolution_three]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X]
    norm_num
  have hnd : ¬ (X ^ 3 : ℝ[X]).roots.Nodup := by
    rw [roots_X_pow, Multiset.nodup_iff_count_le_one]
    push Not
    exact ⟨0, by simp⟩
  have h₁ : Phi (X ^ 3 + X) = 0 := by
    rw [Phi, hroots]
    simp
  have h₃ : Phi (X ^ 3) = ⊤ := by
    simp only [Phi, hnd, ↓reduceIte]
  rw [hconv, h₁, h₃]
  simp

end MathlibExt.Algebra.FiniteAdditiveConvolutionWanted
