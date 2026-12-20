/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Polynomial.Wronskian.RealCriticalPoints
import Mathlib.Tactic.LinearCombination

/-! Clients and boundary cases for the real critical points theorem. -/

open Polynomial
open scoped Polynomial

private theorem cubic_roots_real (a : ℂ) (ha : a ≠ 0) (z : ℂ)
    (hz : (wronskian 1 (C a * X ^ 3)).eval z = 0) : z.im = 0 := by
  simp only [wronskian, derivative_one, zero_mul, sub_zero, one_mul, derivative_C_mul,
    derivative_pow, derivative_X, mul_one, eval_mul, eval_C, eval_pow, eval_X] at hz
  have hthree : (3 : ℂ) ≠ 0 := by norm_num
  have hz' : z = 0 := by
    by_contra h
    exact pow_ne_zero 2 h ((mul_eq_zero.mp
      ((mul_eq_zero.mp hz).resolve_left ha)).resolve_left hthree)
  simp [hz']

private theorem real_cubic :
    ∃ (P Q : ℝ[X]) (a b c d : ℂ),
      Q ≠ 0 ∧ a * d - b * c ≠ 0 ∧
      (X : ℂ[X]) ^ 3 = C a * P.map Complex.ofRealHom + C b * Q.map Complex.ofRealHom ∧
      1 = C c * P.map Complex.ofRealHom + C d * Q.map Complex.ofRealHom :=
  exists_real_basis_of_wronskian_roots_real _ _ one_ne_zero isCoprime_one_right
    (by simpa using cubic_roots_real 1 one_ne_zero)

private theorem rotated_cubic :
    ∃ (P Q : ℝ[X]) (a b c d : ℂ),
      Q ≠ 0 ∧ a * d - b * c ≠ 0 ∧
      C Complex.I * X ^ 3 = C a * P.map Complex.ofRealHom + C b * Q.map Complex.ofRealHom ∧
      1 = C c * P.map Complex.ofRealHom + C d * Q.map Complex.ofRealHom :=
  exists_real_basis_of_wronskian_roots_real _ _ one_ne_zero isCoprime_one_right
    (cubic_roots_real Complex.I Complex.I_ne_zero)

private noncomputable def quadratic : ℂ[X] := X ^ 2 + C Complex.I * X

private theorem quadratic_nonreal_critical_point :
    IsCoprime quadratic 1 ∧
      ∃ z : ℂ, (wronskian 1 quadratic).eval z = 0 ∧ z.im ≠ 0 := by
  refine ⟨isCoprime_one_right, -Complex.I / 2, ?_, ?_⟩
  · simp [quadratic, wronskian, derivative_pow]
    ring
  · rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.neg_im,
      Complex.I_im]
    norm_num

private theorem quadratic_no_real_basis :
    ¬ ∃ (P Q : ℝ[X]) (a b c d : ℂ),
      Q ≠ 0 ∧ a * d - b * c ≠ 0 ∧
      quadratic = C a * P.map Complex.ofRealHom + C b * Q.map Complex.ofRealHom ∧
      1 = C c * P.map Complex.ofRealHom + C d * Q.map Complex.ofRealHom := by
  rintro ⟨P, Q, a, b, c, d, _, hdet, hp, hq⟩
  have hp₁ : Complex.I = a * (P.coeff 1 : ℂ) + b * (Q.coeff 1 : ℂ) := by
    simpa [quadratic, coeff_add, coeff_X_pow, coeff_X, coeff_C_mul, coeff_map]
      using congrArg (fun f : ℂ[X] => f.coeff 1) hp
  have hp₂ : 1 = a * (P.coeff 2 : ℂ) + b * (Q.coeff 2 : ℂ) := by
    simpa [quadratic, coeff_add, coeff_X_pow, coeff_X, coeff_C_mul, coeff_map]
      using congrArg (fun f : ℂ[X] => f.coeff 2) hp
  have hq₁ : 0 = c * (P.coeff 1 : ℂ) + d * (Q.coeff 1 : ℂ) := by
    simpa [coeff_one, coeff_add, coeff_C_mul, coeff_map] using congrArg (fun f : ℂ[X] => f.coeff 1) hq
  have hq₂ : 0 = c * (P.coeff 2 : ℂ) + d * (Q.coeff 2 : ℂ) := by
    simpa [coeff_one, coeff_add, coeff_C_mul, coeff_map] using congrArg (fun f : ℂ[X] => f.coeff 2) hq
  -- The two real coefficient rows belong to the kernel of the denominator row.
  have hcross : (P.coeff 1 : ℂ) * (Q.coeff 2 : ℂ) - (P.coeff 2 : ℂ) * (Q.coeff 1 : ℂ) = 0 := by
    by_cases hc : c = 0
    · have hd : d ≠ 0 := fun hd => hdet (by simp [hc, hd])
      apply (mul_eq_zero.mp (show d * _ = 0 by
        linear_combination (P.coeff 2 : ℂ) * hq₁ - (P.coeff 1 : ℂ) * hq₂)).resolve_left hd
    · apply (mul_eq_zero.mp (show c * _ = 0 by
        linear_combination (Q.coeff 1 : ℂ) * hq₂ - (Q.coeff 2 : ℂ) * hq₁)).resolve_left hc
  have hs₁ : -Complex.I = star a * (P.coeff 1 : ℂ) + star b * (Q.coeff 1 : ℂ) := by
    simpa using congrArg star hp₁
  have hs₂ : 1 = star a * (P.coeff 2 : ℂ) + star b * (Q.coeff 2 : ℂ) := by
    simpa using congrArg star hp₂
  have h : (a * (P.coeff 1 : ℂ) + b * (Q.coeff 1 : ℂ)) *
        (star a * (P.coeff 2 : ℂ) + star b * (Q.coeff 2 : ℂ)) =
      (star a * (P.coeff 1 : ℂ) + star b * (Q.coeff 1 : ℂ)) *
        (a * (P.coeff 2 : ℂ) + b * (Q.coeff 2 : ℂ)) := by
    linear_combination (a * star b - b * star a) * hcross
  rw [← hp₁, ← hp₂, ← hs₁, ← hs₂] at h
  have him := congrArg Complex.im h
  norm_num at him

private theorem zero_denominator :
    IsCoprime (1 : ℂ[X]) 0 ∧
      ¬ (∀ z : ℂ, (wronskian 0 (1 : ℂ[X])).eval z = 0 → z.im = 0) := by
  refine ⟨isCoprime_one_left, fun h => ?_⟩
  simpa using h Complex.I (by simp)
