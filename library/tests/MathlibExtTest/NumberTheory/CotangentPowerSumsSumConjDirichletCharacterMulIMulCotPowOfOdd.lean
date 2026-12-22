/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CotangentPowerSumsSumConjDirichletCharacterMulIMulCotPowOfOdd
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Tests for Girstmair's cotangent power sums
-/

open Finset MetaMathlibExt

private def modFour : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma modFour_odd : modFour (-1) = -1 := by
  change ((ZMod.χ₄ (-1) : ℤ) : ℂ) = -1
  rw [show ZMod.χ₄ (-1) = -1 by decide]
  norm_num

private noncomputable def modTwelve : DirichletCharacter ℂ 12 :=
  modFour.changeLevel (by decide)

private lemma modTwelve_odd : modTwelve (-1) = -1 := by
  change (modFour.changeLevel (show 4 ∣ 12 by decide)) ((-1 : ℤ) : ZMod 12) = -1
  have hc : IsCoprime (-1 : ℤ) 12 := ⟨-1, 0, by norm_num⟩
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hc]
  exact modFour_odd

private noncomputable def gauss {n : ℕ} (χ : DirichletCharacter ℂ n) : ℂ :=
  ∑ k ∈ Icc 1 χ.conductor, starRingEnd ℂ (χ.primitiveCharacter k) *
    Complex.exp (2 * Real.pi * Complex.I * k / χ.conductor)

private noncomputable def bernoulliTerm {n : ℕ} (χ : DirichletCharacter ℂ n) (j : ℕ) : ℂ :=
  (2 * n : ℂ) ^ j / (j * (χ.conductor : ℂ) ^ j) *
    (∏ p ∈ n.primeFactors, (1 - starRingEnd ℂ (χ.primitiveCharacter p) / (p : ℂ) ^ j)) *
    ((χ.conductor : ℂ) ^ (j - 1) * ∑ k ∈ Icc 1 χ.conductor,
      (((Polynomial.bernoulli j).eval ((k : ℚ) / χ.conductor) : ℚ) : ℂ) * χ.primitiveCharacter k)

-- The first power has only the linear Bernoulli term.
example :
    (∑ k ∈ ({1, 3} : Finset ℕ),
      starRingEnd ℂ (modFour k) * (Complex.I * Real.cot (Real.pi * k / ((4 : ℕ) : ℝ)))) =
      -gauss modFour * bernoulliTerm modFour 1 := by
  have h := sum_conj_dirichletCharacter_mul_I_mul_cot_pow_of_odd
    (n := 4) (by decide) (r := 1) (by decide) modFour modFour_odd
  rw [show (Icc 1 4).filter (fun k => Nat.Coprime k 4) = {1, 3} by decide,
    show (Icc 1 1).filter Odd = {1} by decide, sum_singleton] at h
  simpa only [gauss, bernoulliTerm, pow_one, cotangentPowerCoeff_one_one, Rat.cast_one,
    one_mul, neg_mul, mul_neg] using h

-- Lifting to level twelve introduces the Euler factor at three.
-- The cubic power retains both odd Bernoulli indices.
example :
    (∑ k ∈ ({1, 5, 7, 11} : Finset ℕ),
      starRingEnd ℂ (modTwelve k) * (Complex.I * Real.cot (Real.pi * k / ((12 : ℕ) : ℝ))) ^ 3) =
      -gauss modTwelve *
        (bernoulliTerm modTwelve 1 + (1 / 2 : ℂ) * bernoulliTerm modTwelve 3) := by
  have h := sum_conj_dirichletCharacter_mul_I_mul_cot_pow_of_odd
    (n := 12) (by decide) (r := 3) (by decide) modTwelve modTwelve_odd
  rw [show (Icc 1 12).filter (fun k => Nat.Coprime k 12) = {1, 5, 7, 11} by decide,
    show (Icc 1 3).filter Odd = {1, 3} by decide,
    sum_insert (s := ({3} : Finset ℕ)) (a := 1) (by decide), sum_singleton] at h
  have h₁ : cotangentPowerCoeff 3 1 = 1 := by
    unfold cotangentPowerCoeff
    rw [show Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
      sum_insert (s := ({2, 3} : Finset ℕ)) (a := 1) (by decide),
      sum_insert (s := ({3} : Finset ℕ)) (a := 2) (by decide), sum_singleton]
    norm_num [Nat.stirlingFirst, Nat.choose, Nat.factorial]
  have h₃ : cotangentPowerCoeff 3 3 = 1 / 2 := by
    rw [cotangentPowerCoeff, Icc_self, sum_singleton]
    norm_num [Nat.stirlingFirst, Nat.choose, Nat.factorial]
  simpa only [gauss, bernoulliTerm, h₁, h₃, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat,
    one_mul, neg_mul, mul_neg, mul_assoc, mul_div_assoc] using h

-- Conductor one: the totient term is 2 and the Euler factors at 2 and 3 both contribute.
example :
    ∑ k ∈ ({1, 5} : Finset ℕ), starRingEnd ℂ ((1 : DirichletCharacter ℂ 6) k) *
      (Complex.I * Real.cot (Real.pi * k / (6 : ℝ))) ^ 2 = -6 := by
  have h := sum_conj_dirichletCharacter_mul_I_mul_cot_pow_of_even (n := 6) (by decide)
    (r := 2) (by decide) (by decide) 1 (MulChar.one_apply isUnit_neg_one)
  rw [show (Icc 1 6).filter (fun k => Nat.Coprime k 6) = {1, 5} by decide,
    show (Icc 1 2).filter Even = {2} by decide, sum_singleton, cotangentPowerCoeff_two_two,
    DirichletCharacter.primitiveCharacter_one, DirichletCharacter.conductor_one,
    show Nat.primeFactors 6 = {2, 3} by
      rw [show 6 = 2 * 3 by rfl, Nat.primeFactors_mul (by decide) (by decide),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, singleton_union],
    show Nat.totient 6 = 2 by decide,
    prod_insert (by decide : 2 ∉ ({3} : Finset ℕ)), prod_singleton] at h
  have hu (k : ZMod 1) : (1 : DirichletCharacter ℂ 1) k = 1 := by
    rw [Subsingleton.elim k 1, map_one]
  norm_num [hu, Complex.exp_two_pi_mul_I, Polynomial.bernoulli_eval_one, bernoulli'_two] at h
  simpa using h

-- The nonprincipal even character modulo eight contributes no totient term.
example :
    let χ : DirichletCharacter ℂ 8 := ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)
    (∑ k ∈ ({1, 3, 5, 7} : Finset ℕ), starRingEnd ℂ (χ k) *
      (Complex.I * Real.cot (Real.pi * k / ((8 : ℕ) : ℝ))) ^ 2) =
        -gauss χ * bernoulliTerm χ 2 := by
  intro χ
  have he : χ (-1) = 1 := by
    change ((ZMod.χ₈ (-1) : ℤ) : ℂ) = 1
    rw [show ZMod.χ₈ (-1) = 1 by decide, Int.cast_one]
  have hn : χ ≠ 1 := by
    intro h
    have hv : χ 3 = -1 := by
      change ((ZMod.χ₈ 3 : ℤ) : ℂ) = -1
      rw [show ZMod.χ₈ 3 = -1 by decide, Int.cast_neg, Int.cast_one]
    rw [h, MulChar.one_apply (by decide : IsUnit (3 : ZMod 8))] at hv
    norm_num at hv
  have h := sum_conj_dirichletCharacter_mul_I_mul_cot_pow_of_even (n := 8) (by decide)
    (r := 2) (by decide) (by decide) χ he
  rw [show (Icc 1 8).filter (fun k => Nat.Coprime k 8) = {1, 3, 5, 7} by decide,
    show (Icc 1 2).filter Even = {2} by decide, sum_singleton, ite_eq_right hn] at h
  simpa only [gauss, bernoulliTerm, cotangentPowerCoeff_two_two, Rat.cast_neg, Rat.cast_one,
    zero_add, neg_mul, one_mul, neg_div, mul_neg] using h
