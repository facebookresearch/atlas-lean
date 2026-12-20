/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Gamma.TwoAdicRatioProduct
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

open Complex

/-- The `j`-th factor of the product, as the theorem states it. -/
private noncomputable def ratioFactor (a z : ℂ) (j : ℕ) : ℂ :=
  Gamma (a / 2 ^ (j + 1) + 1 / 2) ^ 2 /
    (Gamma (a / 2 ^ (j + 1) + 1 / 2 - I * (z / 2 ^ (j + 1))) *
      Gamma (a / 2 ^ (j + 1) + 1 / 2 + I * (z / 2 ^ (j + 1))))

private theorem product_eq (a z : ℂ) (ha : ∀ n : ℕ, a ≠ -((n : ℂ) + 1)) :
    Gamma (a + 1) ^ 2 / (Gamma (a + 1 - I * z) * Gamma (a + 1 + I * z)) =
      ∏' j, ratioFactor a z j :=
  MetaMathlibExt.gamma_ratio_eq_tprod_twoAdic a z ha

private theorem zero_ne_neg_succ (n : ℕ) : (0 : ℂ) ≠ -((n : ℂ) + 1) := by
  intro h
  have h' : ((n + 1 : ℕ) : ℂ) = 0 := by
    push_cast
    linear_combination h
  exact n.succ_ne_zero (Nat.cast_eq_zero.1 h')

private theorem one_ne_neg_succ (n : ℕ) : (1 : ℂ) ≠ -((n : ℂ) + 1) := by
  intro h
  have h' : ((n + 2 : ℕ) : ℂ) = 0 := by
    push_cast
    linear_combination h
  exact (n + 1).succ_ne_zero (Nat.cast_eq_zero.1 h')

-- At `z = 0`, with `a = 1`, both sides are evaluated independently: every ratio is
-- `Γ(x)² / (Γ(x) Γ(x)) = 1` with `Re x > 0`, so the theorem reads `1 = 1` here.
example : Gamma (1 + 1) ^ 2 / (Gamma (1 + 1 - I * 0) * Gamma (1 + 1 + I * 0)) = 1 ∧
    ∏' j, ratioFactor 1 0 j = 1 := by
  have hpos (x : ℂ) (hx : 0 < x.re) : Gamma x ^ 2 / (Gamma x * Gamma x) = 1 := by
    rw [← pow_two]
    exact div_self (pow_ne_zero 2 (Gamma_ne_zero_of_re_pos hx))
  have hfac (j : ℕ) : ratioFactor 1 0 j = 1 := by
    have hx : (1 : ℂ) / 2 ^ (j + 1) + 1 / 2 = ((1 / 2 ^ (j + 1) + 1 / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    simp only [ratioFactor, zero_div, mul_zero, sub_zero, add_zero]
    exact hpos _ (by rw [hx, ofReal_re]; positivity)
  refine ⟨?_, ?_⟩
  · simp only [mul_zero, sub_zero, add_zero]
    exact hpos _ (by norm_num)
  · simp only [hfac, tprod_one]

example : Gamma (1 + 1) ^ 2 / (Gamma (1 + 1 - I * 0) * Gamma (1 + 1 + I * 0)) =
    ∏' j, ratioFactor 1 0 j :=
  product_eq 1 0 one_ne_neg_succ

private theorem neg_half_ne_neg_natCast (m : ℕ) : (-1 / 2 : ℂ) ≠ -m := by
  intro h
  have h' : ((2 * m : ℕ) : ℂ) = 1 := by
    push_cast
    linear_combination 2 * h
  have := Nat.cast_eq_one.1 h'
  omega

private theorem I_mul_neg_two_I : I * (-2 * I) = 2 := by
  linear_combination -2 * I_sq

-- A pole in a denominator: for `a = 0` and `z = -2i`, `a + 1 - iz = -1` is a pole of `Γ`, so the
-- left side is `0`. In the product, the first factor does not vanish; the pole reappears one level
-- down, where the factor `j = 1` has `Γ(0) = 0` in its denominator.
example : Gamma (0 + 1) ^ 2 / (Gamma (0 + 1 - I * (-2 * I)) * Gamma (0 + 1 + I * (-2 * I))) = 0 ∧
    ratioFactor 0 (-2 * I) 0 ≠ 0 ∧ ratioFactor 0 (-2 * I) 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (0 : ℂ) + 1 - I * (-2 * I) = -(1 : ℕ) := by
      rw [I_mul_neg_two_I]
      push_cast
      ring
    rw [h, Gamma_neg_nat_eq_zero, zero_mul, div_zero]
  · have h₁ : (0 : ℂ) / 2 ^ (0 + 1) + 1 / 2 - I * (-2 * I / 2 ^ (0 + 1)) = -1 / 2 := by
      linear_combination I_sq
    have h₂ : (0 : ℂ) / 2 ^ (0 + 1) + 1 / 2 + I * (-2 * I / 2 ^ (0 + 1)) = 3 / 2 := by
      linear_combination -I_sq
    have h₃ : (0 : ℂ) / 2 ^ (0 + 1) + 1 / 2 = 1 / 2 := by ring
    rw [ratioFactor, h₁, h₂, h₃]
    refine div_ne_zero (pow_ne_zero 2 (Gamma_ne_zero_of_re_pos (by norm_num)))
      (mul_ne_zero (Gamma_ne_zero neg_half_ne_neg_natCast) (Gamma_ne_zero_of_re_pos (by norm_num)))
  · have h : (0 : ℂ) / 2 ^ (1 + 1) + 1 / 2 - I * (-2 * I / 2 ^ (1 + 1)) = 0 := by
      linear_combination I_sq / 2
    rw [ratioFactor, h, Gamma_zero, zero_mul, div_zero]

example : (∏' j, ratioFactor 0 (-2 * I) j) = 0 := by
  rw [← product_eq 0 (-2 * I) zero_ne_neg_succ]
  have h : (0 : ℂ) + 1 - I * (-2 * I) = -(1 : ℕ) := by
    rw [I_mul_neg_two_I]
    push_cast
    ring
  rw [h, Gamma_neg_nat_eq_zero, zero_mul, div_zero]

-- At `a = 0` the reflection formula evaluates the left side, so the theorem gives the product
-- formula `∏ⱼ Γ(1/2)² / (Γ(1/2 - iz/2^{j+1}) Γ(1/2 + iz/2^{j+1})) = sin(π i z) / (π i z)`.
example (z : ℂ) (hz : z ≠ 0) :
    ∏' j, ratioFactor 0 z j = Complex.sin (Real.pi * (I * z)) / (Real.pi * (I * z)) := by
  rw [← product_eq 0 z zero_ne_neg_succ]
  have hIz : I * z ≠ 0 := mul_ne_zero I_ne_zero hz
  have h₁ : Gamma (0 + 1 + I * z) = I * z * Gamma (I * z) := by
    rw [zero_add, add_comm, Gamma_add_one _ hIz]
  rw [h₁, zero_add, Gamma_one, one_pow,
    show Gamma (1 - I * z) * (I * z * Gamma (I * z)) = I * z * (Gamma (I * z) * Gamma (1 - I * z))
      by ring, Gamma_mul_Gamma_one_sub]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring
