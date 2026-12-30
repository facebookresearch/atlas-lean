/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`OpenConjectures/NumberTheory/OeisA79727` (Formal Conjectures), for the definitions and statement.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors
-/

module

public import MathlibExt.NumberTheory.OeisA3625Defs
public import MathlibExt.NumberTheory.OeisA79727Defs
public import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.CentralBinomialCube.Internal.CubeSum
import MathlibExt.NumberTheory.CentralBinomialCube.Internal.LegendreLift
import MathlibExt.RingTheory.Polynomial.ShiftedLegendreSquare

/-!
# Bala's second central binomial-cube supercongruence

For every prime `p ≡ 3, 5` or `6 (mod 7)`, `∑_{k=0}^{p(p-1)} C(2k, k)³ ≡ p² (mod p³)`.

The formulation and credit follow `WantedExt.NumberTheory.OeisA79727Wanted`: Bala's conjecture 2
in OEIS A079727. The proof is formalized here.
-/

namespace MathlibExt.NumberTheory.OeisA79727Wanted

open MathlibExt.NumberTheory.OeisA3625Wanted

@[expose] public section

/-- Bala's conjecture 2 in OEIS A079727: for every prime p ≡ 3, 5 or 6 (mod 7), a(p(p − 1)) ≡ p²
(mod p³). -/
def central_binomial_cube_prime_predecessor_congruence : Prop :=
  ∀ p : ℕ, IsPrimeThreeFiveSixModSeven p →
    Nat.ModEq (p ^ 3) (centralBinomialCubeSum (p * (p - 1))) (p ^ 2)

end

open Polynomial Finset MathlibExt.NumberTheory.CentralBinomialCubeInternal

variable {p m : ℕ} [Fact p.Prime]

-- For a prime `p = 2m + 1` in the residue classes `3, 5, 6` modulo `7`, `(-7)^m = -1` in `ZMod p`.
private lemma neg_seven_pow (h : 2 * m + 1 = p) (hmod : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    (-7 : ZMod p) ^ m = -1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by omega
  have hleg : legendreSym 7 p = -1 := by
    rw [legendreSym.mod 7 (p : ℤ), show (p : ℤ) % ((7 : ℕ) : ℤ) = ((p % 7 : ℕ) : ℤ) by
      push_cast; rfl]
    rcases hmod with h3 | h5 | h6
    · rw [h3]; norm_num
    · rw [h5]; norm_num
    · rw [h6]; norm_num
  rw [legendreSym.quadratic_reciprocity' hp2 (by decide : 7 ≠ 2),
    show 7 / 2 = (3 : ℕ) by decide, mul_comm (p / 2) 3, pow_mul,
    show (-1 : ℤ) ^ 3 = -1 by decide] at hleg
  have he := congrArg (Int.castRingHom (ZMod p)) hleg
  simp only [map_mul, map_neg, map_one, map_pow, Int.coe_castRingHom, legendreSym.eq_pow,
    Int.cast_ofNat, Nat.cast_ofNat, ← mul_pow, neg_one_mul, show p / 2 = m by omega] at he
  exact he

-- For a prime `p = 2m + 1` with `(-7)^m = -1` in `ZMod p`, `M = pm + m` and `cₖ` the coefficients
-- of the shifted Legendre polynomial of degree `M`: `∑_{k ≤ M} cₖ C(2k, k) 16^k ≡ p² (mod p³)`.
private lemma squareValue_modEq (h : 2 * m + 1 = p) (hn : (-7 : ZMod p) ^ m = -1) :
    (∑ k ∈ range (p * m + m + 1),
      (shiftedLegendre (p * m + m)).coeff k * k.centralBinom * 16 ^ k : ℤ) ≡
        (p : ℤ) ^ 2 [ZMOD (p : ℤ) ^ 3] := by
  set Q := ∑ k ∈ range (p * m + m + 1),
    (shiftedLegendre (p * m + m)).coeff k * k.centralBinom * 16 ^ k with hQ
  set r : QuadraticAlgebra ℤ (-4) 3 := QuadraticAlgebra.omega
  have hr : r ^ 2 = 3 * r - 4 := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp; ring
  set z := aeval (r ^ 2) (shiftedLegendre (p * m + m))
  have hs : z ^ 2 = (Q : QuadraticAlgebra ℤ (-4) 3) := by
    have hw : r ^ 2 * (1 - r ^ 2) = 16 := by linear_combination -(r ^ 2 + 3 * r + 4) * hr
    rw [← map_pow, shiftedLegendre_sq]
    simp only [map_sum, map_mul, map_pow, map_sub, map_one, aeval_X, hw, map_intCast, hQ,
      Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat, eq_intCast,
      map_natCast]
  set φ := QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod (p ^ 2))) (-4 : ℤ) 3
  have hz : φ z = (((-1) ^ m * p : ℤ) : QuadraticAlgebra (ZMod (p ^ 2)) _ _) := by
    have he : φ z = aeval (φ r ^ 2) (shiftedLegendre (p * m + m)) := by
      have := (aeval_algHom_apply φ.toIntAlgHom (r ^ 2) (shiftedLegendre (p * m + m))).symm
      simpa only [RingHom.toIntAlgHom_apply, map_pow] using this
    have hφr : φ r = QuadraticAlgebra.omega := QuadraticAlgebra.mapRingHom_omega _ _ _
    rw [he, hφr, legendre_lift h hn (by simp) (by simp)]
    push_cast; rfl
  have hre := congrArg QuadraticAlgebra.re hz
  have him := congrArg QuadraticAlgebra.im hz
  rw [QuadraticAlgebra.re_intCast] at hre
  rw [QuadraticAlgebra.im_intCast] at him
  have hre' : ((z.re : ℤ) : ZMod (p ^ 2)) = (((-1) ^ m * p : ℤ) : ZMod (p ^ 2)) := hre
  have him' : ((z.im : ℤ) : ZMod (p ^ 2)) = ((0 : ℤ) : ZMod (p ^ 2)) := by
    rw [Int.cast_zero]; exact him
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hre' him'
  obtain ⟨s, hs'⟩ := hre'
  obtain ⟨t, ht⟩ := him'
  have hQz : Q = z.re * z.re + -4 * z.im * z.im := by
    have := congrArg QuadraticAlgebra.re hs
    rw [sq, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast] at this
    exact this.symm
  rw [Int.modEq_iff_dvd]
  push_cast at hs' ht
  have hzre : z.re = (-1) ^ m * p - p ^ 2 * s := by linear_combination -hs'
  have hzim : z.im = -(p ^ 2 * t) := by linear_combination -ht
  have h1 : ((-1 : ℤ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  refine ⟨2 * (-1) ^ m * s - p * s ^ 2 + 4 * p * t ^ 2, ?_⟩
  rw [hQz, hzre, hzim]
  linear_combination (-(p : ℤ) ^ 2) * h1

/-- Bala's conjecture 2 in OEIS A079727: for every prime p ≡ 3, 5 or 6 (mod 7), a(p(p − 1)) ≡ p²
(mod p³).

Moved from `OpenConjectures/NumberTheory/OeisA79727`. -/
public theorem central_binomial_cube_prime_predecessor_congruence_holds :
    central_binomial_cube_prime_predecessor_congruence := by
  rintro p ⟨hpp, hmod⟩
  have : Fact p.Prime := ⟨hpp⟩
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨m, hm⟩ := hpp.odd_of_ne_two hp2
  have h : 2 * m + 1 = p := hm.symm
  have hQ := squareValue_modEq h (neg_seven_pow h hmod)
  have hQp : (((∑ k ∈ range (p * m + m + 1),
      (shiftedLegendre (p * m + m)).coeff k * k.centralBinom * 16 ^ k : ℤ)) : ZMod p) = 0 := by
    have h1 := (Int.ModEq.of_dvd (dvd_pow_self (p : ℤ) three_ne_zero) hQ)
    rw [(ZMod.intCast_eq_intCast_iff _ _ p).mpr h1]
    push_cast; rw [ZMod.natCast_self]; ring
  have hA := (cube_sum_modEq h hQp).trans hQ
  rw [centralBinomialCubeSum, ← Int.natCast_modEq_iff, Nat.cast_pow, Nat.cast_pow]
  exact hA

end MathlibExt.NumberTheory.OeisA79727Wanted
