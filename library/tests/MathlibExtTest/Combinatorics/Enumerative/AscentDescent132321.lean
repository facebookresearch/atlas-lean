/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscentDescent132321
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open MetaMathlibExt PowerSeries MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

namespace AscentDescent132321Test

private abbrev R := MvPolynomial (Fin 2) ℚ
private noncomputable abbrev p : R := MvPolynomial.X 0
private noncomputable abbrev q : R := MvPolynomial.X 1
private noncomputable abbrev G := ascDesGF (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0])

private theorem cleared :
    G - X * (C (3 * p) * G) + X ^ 2 * (C (3 * p ^ 2) * G) -
      X ^ 3 * (C (p ^ 3) * G) =
    1 + X * C (1 - 3 * p) + X ^ 2 * C (-2 * p + 3 * p ^ 2 + q) +
      X ^ 3 * C (p ^ 2 - p ^ 3) := by
  have h := ascDesGF_132_321
  dsimp only at h
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg]
  linear_combination h

-- The empty permutation contributes one to the constant coefficient.
private theorem constant : coeff 0 G = 1 := by
  simpa [coeff_one, coeff_X_pow_mul'] using congrArg (coeff 0) cleared

-- At length four there is one increasing permutation and six avoiders with one descent.
example : coeff 4 G = p ^ 3 + 6 * p ^ 2 * q := by
  have h₁ := congrArg (coeff 1) cleared
  have h₂ := congrArg (coeff 2) cleared
  have h₃ := congrArg (coeff 3) cleared
  have h₄ := congrArg (coeff 4) cleared
  norm_num only [map_add, map_sub, coeff_one, coeff_X_pow_mul', coeff_succ_X_mul,
    coeff_C_mul, coeff_C, ite_true, ite_false, constant] at h₁ h₂ h₃ h₄
  have c₁ : coeff 1 G = 1 := by linear_combination h₁
  rw [c₁] at h₂ h₃ h₄
  have c₂ : coeff 2 G = p + q := by linear_combination h₂
  rw [c₂] at h₃ h₄
  have c₃ : coeff 3 G = p ^ 2 + 3 * p * q := by linear_combination h₃
  rw [c₃] at h₄
  linear_combination h₄

private noncomputable abbrev F := classicalStatGF (pattern3 ![0, 2, 1]) (pattern3 ![2, 1, 0])

-- Only the empty permutation has length zero: the constant terms of both sides are one.
example : constantCoeff F = 1 := by
  have h := congrArg constantCoeff classicalStatGF_132_321
  simpa [map_add, map_sub, map_mul, map_pow, constantCoeff_X, constantCoeff_C] using h

private abbrev R₁₀ := MvPolynomial (Fin 10) ℚ

private theorem coeff_one_mul' (f g : PowerSeries R₁₀) :
    coeff 1 (f * g) = coeff 1 f * constantCoeff g + constantCoeff f * coeff 1 g := by
  rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl, Finset.sum_pair (by simp)]
  simp only [coeff_zero_eq_constantCoeff]
  ring

private theorem coeff_one_pow (f : PowerSeries R₁₀) (n : ℕ) :
    coeff 1 (f ^ n) = n * constantCoeff f ^ (n - 1) * coeff 1 f := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, coeff_one_mul', ih, map_pow]
    rcases n with _ | n <;> simp; ring

-- The closed form gives the coefficient `stuv` of `x`, the weight of the one permutation of length
-- one, computed directly in the next example.
example :
    coeff 1 F = MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5 := by
  have h := congrArg (coeff 1) classicalStatGF_132_321
  have h0 := congrArg constantCoeff classicalStatGF_132_321
  simp only [map_mul, map_sub, map_add, map_one, map_pow, constantCoeff_X, constantCoeff_C] at h0
  simp only [coeff_one_mul', coeff_one_pow, map_sub, map_add, map_mul, map_pow, map_one,
    constantCoeff_X, constantCoeff_C, coeff_C, coeff_X, coeff_one, one_ne_zero, ite_false,
    ite_true] at h
  simp at h h0
  rw [h0] at h
  linear_combination h

-- The one permutation of length one has one left-to-right and right-to-left maximum and minimum.
example :
    coeff 1 F = MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 * MvPolynomial.X 5 := by
  have hS : (Finset.univ.filter fun σ : Equiv.Perm (Fin 1) =>
      ¬ HasPattern σ (pattern3 ![0, 2, 1]) ∧ ¬ HasPattern σ (pattern3 ![2, 1, 0])) = {1} := by
    decide
  have hstats : permAscents (1 : Equiv.Perm (Fin 1)) = 0 ∧
      permDescents (1 : Equiv.Perm (Fin 1)) = 0 ∧
      permLeftToRightMaxCount (1 : Equiv.Perm (Fin 1)) = 1 ∧
      permRightToLeftMaxCount (1 : Equiv.Perm (Fin 1)) = 1 ∧
      permLeftToRightMinCount (1 : Equiv.Perm (Fin 1)) = 1 ∧
      permRightToLeftMinCount (1 : Equiv.Perm (Fin 1)) = 1 ∧
      permDoubleAscents (1 : Equiv.Perm (Fin 1)) = 0 ∧
      permDoubleDescents (1 : Equiv.Perm (Fin 1)) = 0 ∧
      permPeaks (1 : Equiv.Perm (Fin 1)) = 0 ∧ permValleys (1 : Equiv.Perm (Fin 1)) = 0 := by
    decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hstats
  rw [F, classicalStatGF, coeff_mk, hS, Finset.sum_singleton]
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

end AscentDescent132321Test
