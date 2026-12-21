/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialClosedForm
import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialGamma

open MetaMathlibExt Polynomial

private theorem eq_of_scaled_comp_eq {p q : ℚ[X]}
    (h : C 16 * X * p.comp (X ^ 2) = C 16 * X * q.comp (X ^ 2)) : p = q := by
  have h16 : (C 16 * X : ℚ[X]) ≠ 0 := mul_ne_zero (C_ne_zero.mpr (by norm_num)) X_ne_zero
  have hdiff : (p - q).comp (X ^ 2) = 0 := by
    rw [sub_comp, mul_left_cancel₀ h16 h, sub_self]
  rcases comp_eq_zero_iff.mp hdiff with hzero | ⟨_, hconst⟩
  · exact sub_eq_zero.mp hzero
  · have hc := congrArg (fun r : ℚ[X] => r.coeff 2) hconst
    simp [coeff_X_pow] at hc

-- The zero-index polynomial admits the all-zero witness, independently of gamma positivity.
example : minusculePolynomialA 0 =
    ∑ k ∈ Finset.range (0 / 2 + 1), C (0 : ℚ) * X ^ k * (1 + X) ^ (0 - 2 * k) := by
  simp only [C_0, zero_mul, Finset.sum_const_zero]
  apply eq_of_scaled_comp_eq
  rw [minusculePolynomialA_comp_sq, zero_comp, mul_zero]
  norm_num [map_mul, map_add]
  simp only [C_ofNat]
  ring

-- Corollary 8 lists N₄ = 20x(1+x)² + 16x². Check both nonzero gamma terms from the closed form.
example : minusculePolynomialA 4 = C 20 * X * (1 + X) ^ 2 + C 16 * X ^ 2 := by
  apply eq_of_scaled_comp_eq
  rw [minusculePolynomialA_comp_sq]
  simp only [add_comp, mul_comp, pow_comp, C_comp, one_comp, X_comp]
  norm_num [map_mul, map_add]
  simp only [C_ofNat]
  ring

-- Client example using the theorem at odd n.
example : ∃ γ : ℕ → ℕ, minusculePolynomialA 5 =
    ∑ k ∈ Finset.range 3, C (γ k : ℚ) * X ^ k * (1 + X) ^ (5 - 2 * k) :=
  minusculePolynomialA_gamma_positive 5
