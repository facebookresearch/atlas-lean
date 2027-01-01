/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesTwo
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRamanujanPsiPrimeDissection
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesQPochhammerPrimeDissection
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRegularTripartitionCountThreeSixMulAddFour
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRegularTripartitionCountTwoModTwelve
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesRegularTripartitionCountTwoThreeDissection
public import MathlibExt.Combinatorics.Enumerative.Partition.RegularTripartitionCongruencesOneDivF1CubeThreeDissection

import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import all MathlibExt.Combinatorics.Enumerative.Partition.QSeriesTransfer
import MathlibExt.Combinatorics.Enumerative.Partition.KTupleRegularPartitions
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection

/-!
# Congruences for `ℓ`-regular tripartitions, `ℓ ∈ {2, 3}` — remaining 3-dissections

Proves the two remaining theorems from Mohammed L. Nadji and Moussa Ahmia, *Congruences for
`l`-Regular Tripartitions for `l` in `{2,3}`*, INTEGERS 24 (2024), Article A86:
* `f2_cube_div_f1_cube_three_dissection` (Toh's 3-dissection of `f_2^3 / f_1^3`, Lemma 1, eq. (3))
* `regularTripartitionCount_three_three_dissection` (the 3-dissection of the generating function
  of 3-regular tripartitions, Theorem 4, eqs. (49)–(51))
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

open QSeriesTransfer

@[expose] public section

local notation "𝔣" => qEulerProduct

/-! ## Toh's 3-dissection of `f_2^3 / f_1^3` via cube roots of unity -/

namespace regularTripartitionComplete

open one_div_f1_pow_four_eight_twelve_two_dissection QPochhammer
open f1_mul_f3_two_dissection (norm_pow_lt_one)

/-- A primitive cube root of unity in `ℂ`. -/
private noncomputable def omega : ℂ :=
  ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private lemma omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  apply Complex.ext
  · simp only [omega, sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp only [omega, sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

private lemma omega_primitive : IsPrimitiveRoot omega 3 := by
  apply isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 3)
  · apply (Polynomial.mem_nthRootsFinset (by decide : 0 < 3) 1).mpr
    linear_combination (omega - 1) * omega_sq_add_omega_add_one
  · intro h
    have := omega_sq_add_omega_add_one
    norm_num [h] at this

private lemma prod_omega_cube (a b : ℂ) :
    (a + b) * (a + omega * b) * (a + omega ^ 2 * b) = a ^ 3 + b ^ 3 := by
  linear_combination (a ^ 2 * b + a * b ^ 2) * omega_sq_add_omega_add_one +
    (a * b ^ 2 + b ^ 3) * omega_primitive.pow_eq_one

private lemma norm_omega : ‖omega‖ = 1 := omega_primitive.norm'_eq_one (by decide)

private lemma norm_omega_mul {q : ℂ} (h : ‖q‖ < 1) : ‖omega * q‖ < 1 := by
  rw [norm_mul, norm_omega, one_mul]; exact h

private lemma norm_omega_sq_mul {q : ℂ} (h : ‖q‖ < 1) : ‖omega ^ 2 * q‖ < 1 := by
  rw [norm_mul, norm_pow, norm_omega, one_pow, one_mul]; exact h

private lemma omega_ne_zero : omega ≠ 0 := omega_primitive.ne_zero (by decide)

private lemma euler_eq_qPoch {q : ℂ} (hq : ‖q‖ < 1) :
    eulerFunction q = qPochhammerInfRaw q q := by
  rw [eulerFunction_eq_tprod hq, qPochhammerInfRaw_eq_tprod]
  refine tprod_congr fun n => ?_
  rw [pow_succ']

private lemma euler_pow_eq_qPoch {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) :
    eulerFunction (q ^ k) = qPochhammerInfRaw (q ^ k) (q ^ k) :=
  euler_eq_qPoch (norm_pow_lt_one hq hk)

private lemma prod_omega_factor_dvd (q : ℂ) (m : ℕ) :
    (1 - q ^ (3 * m)) * (1 - (omega * q) ^ (3 * m)) * (1 - (omega ^ 2 * q) ^ (3 * m)) =
      (1 - q ^ (3 * m)) ^ 3 := by
  rw [mul_pow, mul_pow, pow_mul omega 3 m, omega_primitive.pow_eq_one, one_pow, one_mul,
    ← pow_mul omega 2 (3 * m), show 2 * (3 * m) = 3 * (2 * m) by ring, pow_mul omega 3 (2 * m),
    omega_primitive.pow_eq_one, one_pow, one_mul]
  ring

private lemma prod_omega_factor_mod1 (q : ℂ) (m : ℕ) :
    (1 - q ^ (3 * m + 1)) * (1 - (omega * q) ^ (3 * m + 1)) *
        (1 - (omega ^ 2 * q) ^ (3 * m + 1)) =
      1 - q ^ (3 * (3 * m + 1)) := by
  have h1 : omega ^ (3 * m + 1) = omega := by
    rw [pow_add, pow_mul, omega_primitive.pow_eq_one, one_pow, one_mul, pow_one]
  have h2 : (omega ^ 2) ^ (3 * m + 1) = omega ^ 2 := by
    rw [← pow_mul, show 2 * (3 * m + 1) = 3 * (2 * m) + 2 by ring, pow_add, pow_mul,
      omega_primitive.pow_eq_one, one_pow, one_mul]
  rw [mul_pow, mul_pow, h1, h2]
  have h3 : q ^ (3 * (3 * m + 1)) = (q ^ (3 * m + 1)) ^ 3 := by rw [← pow_mul]; ring_nf
  rw [h3]
  have hp := prod_omega_cube 1 (-(q ^ (3 * m + 1)))
  linear_combination hp

private lemma prod_omega_factor_mod2 (q : ℂ) (m : ℕ) :
    (1 - q ^ (3 * m + 2)) * (1 - (omega * q) ^ (3 * m + 2)) *
        (1 - (omega ^ 2 * q) ^ (3 * m + 2)) =
      1 - q ^ (3 * (3 * m + 2)) := by
  have h1 : omega ^ (3 * m + 2) = omega ^ 2 := by
    rw [pow_add, pow_mul, omega_primitive.pow_eq_one, one_pow, one_mul]
  have h2 : (omega ^ 2) ^ (3 * m + 2) = omega := by
    rw [← pow_mul, show 2 * (3 * m + 2) = 3 * (2 * m + 1) + 1 by ring, pow_add, pow_mul,
      omega_primitive.pow_eq_one, one_pow, one_mul, pow_one]
  rw [mul_pow, mul_pow, h1, h2]
  have h3 : q ^ (3 * (3 * m + 2)) = (q ^ (3 * m + 2)) ^ 3 := by rw [← pow_mul]; ring_nf
  rw [h3]
  have hp := prod_omega_cube 1 (-(q ^ (3 * m + 2)))
  linear_combination hp

/-- Grouping `eulerFunction q` into blocks of 3 consecutive factors. -/
private lemma hasProd_euler_mod3 {q : ℂ} (h : ‖q‖ < 1) :
    HasProd (fun m : ℕ =>
      (1 - q ^ (3 * m + 1)) * (1 - q ^ (3 * m + 2)) * (1 - q ^ (3 * m + 3)))
      (eulerFunction q) := by
  have hp := (Nat.divModEquiv 3).symm.hasProd_iff.mpr (hasProd_eulerFunction h)
  refine hp.prod_fiberwise fun m => ?_
  change HasProd (fun i : Fin 3 => 1 - q ^ (m * 3 + i.val + 1)) _
  convert hasProd_fintype _ using 1
  rw [Fin.prod_univ_three]
  norm_num
  ring_nf

/-- Cube-root-of-unity norm identity: `f₁(q) f₁(ωq) f₁(ω²q) f₉(q) = f₃(q)⁴`. -/
private lemma euler_prod_omega {q : ℂ} (h : ‖q‖ < 1) :
    eulerFunction q * eulerFunction (omega * q) * eulerFunction (omega ^ 2 * q) *
        eulerFunction (q ^ 9) =
      eulerFunction (q ^ 3) ^ 4 := by
  have h0 := hasProd_euler_mod3 h
  have h1 := hasProd_euler_mod3 (norm_omega_mul h)
  have h2 := hasProd_euler_mod3 (norm_omega_sq_mul h)
  have h9 := (hasProd_eulerFunction (norm_pow_lt_one h (by decide : (9 : ℕ) ≠ 0))).congr_fun
    (g := fun m : ℕ => 1 - q ^ (9 * m + 9)) (fun m => by rw [← pow_mul]; ring_nf)
  have hlhs := ((h0.mul h1).mul h2).mul h9
  have h3 := hasProd_euler_mod3 (norm_pow_lt_one h (by decide : (3 : ℕ) ≠ 0))
  have h3' := (hasProd_eulerFunction (norm_pow_lt_one h (by decide : (3 : ℕ) ≠ 0))).congr_fun
    (g := fun m : ℕ => 1 - q ^ (3 * m + 3)) (fun m => by rw [← pow_mul]; ring_nf)
  have hrhs := h3.mul ((h3'.mul h3').mul h3')
  have hval : eulerFunction (q ^ 3) *
      (eulerFunction (q ^ 3) * eulerFunction (q ^ 3) * eulerFunction (q ^ 3)) =
      eulerFunction (q ^ 3) ^ 4 := by ring
  rw [hval] at hrhs
  refine hlhs.unique (hrhs.congr_fun fun m => ?_)
  have f1 := prod_omega_factor_mod1 q m
  have f2 := prod_omega_factor_mod2 q m
  have f3 := prod_omega_factor_dvd q (m + 1)
  have heq1 : 3 * m + 3 = 3 * (m + 1) := by ring
  have heq3 : (q ^ 3) ^ (3 * m + 1) = q ^ (3 * (3 * m + 1)) := by rw [← pow_mul]
  have heq4 : (q ^ 3) ^ (3 * m + 2) = q ^ (3 * (3 * m + 2)) := by rw [← pow_mul]
  have heq5 : (q ^ 3) ^ (3 * m + 3) = q ^ (9 * m + 9) := by rw [← pow_mul]; ring_nf
  rw [heq3, heq4, heq5, ← f1, ← f2, heq1]
  have hcube : (1 - q ^ (3 * (m + 1))) * (1 - q ^ (3 * (m + 1))) * (1 - q ^ (3 * (m + 1))) =
      (1 - q ^ (3 * (m + 1))) ^ 3 := by ring
  rw [hcube, ← f3]
  ring

private lemma omega_pow_three_mul (k : ℕ) (q : ℂ) : (omega * q) ^ (3 * k) = q ^ (3 * k) := by
  rw [mul_pow, pow_mul, omega_primitive.pow_eq_one, one_pow, one_mul]

private lemma omega_sq_pow_three_mul (k : ℕ) (q : ℂ) :
    (omega ^ 2 * q) ^ (3 * k) = q ^ (3 * k) := by
  rw [mul_pow, ← pow_mul, show 2 * (3 * k) = 3 * (2 * k) by ring, pow_mul,
    omega_primitive.pow_eq_one, one_pow, one_mul]

/-- Analytic 3-dissection of `f₁² / f₂` in terms of `eulerFunction`. -/
private lemma f1_sq_div_f2_dissection {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    eulerFunction q ^ 2 / eulerFunction (q ^ 2) =
      eulerFunction (q ^ 9) ^ 2 / eulerFunction (q ^ 18) -
        2 * q * (eulerFunction (q ^ 3) * eulerFunction (q ^ 18) ^ 2 /
          (eulerFunction (q ^ 6) * eulerFunction (q ^ 9))) := by
  have hc := eulerFunction_sq_mul_three_dissection hq h
  have n2 := eulerFunction_ne_zero (norm_pow_lt_one h two_ne_zero)
  have n6 := eulerFunction_ne_zero (norm_pow_lt_one h (by decide : (6 : ℕ) ≠ 0))
  have n9 := eulerFunction_ne_zero (norm_pow_lt_one h (by decide : (9 : ℕ) ≠ 0))
  have n18 := eulerFunction_ne_zero (norm_pow_lt_one h (by decide : (18 : ℕ) ≠ 0))
  field_simp
  linear_combination hc

/-- Analytic 3-dissection of `f₂² / f₁` in terms of `eulerFunction`. -/
private lemma f2_sq_div_f1_dissection {q : ℂ} (h : ‖q‖ < 1) :
    eulerFunction (q ^ 2) ^ 2 / eulerFunction q =
      eulerFunction (q ^ 6) * eulerFunction (q ^ 9) ^ 2 /
          (eulerFunction (q ^ 3) * eulerFunction (q ^ 18)) +
        q * (eulerFunction (q ^ 18) ^ 2 / eulerFunction (q ^ 9)) := by
  have hr := ramanujanPsi_three_dissection q h
  rw [← euler_eq_qPoch h, ← euler_pow_eq_qPoch h two_ne_zero,
    ← euler_pow_eq_qPoch h (by decide : (3 : ℕ) ≠ 0),
    ← euler_pow_eq_qPoch h (by decide : (6 : ℕ) ≠ 0),
    ← euler_pow_eq_qPoch h (by decide : (9 : ℕ) ≠ 0),
    ← euler_pow_eq_qPoch h (by decide : (18 : ℕ) ≠ 0)] at hr
  simpa only [mul_div_assoc] using hr

/-- Analytic Toh 3-dissection of `f₂³ / f₁³` with denominators cleared. -/
private lemma analytic_f2_cube_div_f1_cube {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    eulerFunction (q ^ 2) ^ 3 * eulerFunction (q ^ 3) ^ 8 * eulerFunction (q ^ 9) *
        eulerFunction (q ^ 18) =
      eulerFunction q ^ 3 *
        (eulerFunction (q ^ 3) ^ 7 * eulerFunction (q ^ 6) * eulerFunction (q ^ 9) *
            eulerFunction (q ^ 18) +
          3 * q * eulerFunction (q ^ 6) ^ 4 * eulerFunction (q ^ 9) ^ 6 +
          6 * q ^ 2 * eulerFunction (q ^ 3) * eulerFunction (q ^ 6) ^ 3 *
            eulerFunction (q ^ 9) ^ 3 * eulerFunction (q ^ 18) ^ 3 +
          12 * q ^ 3 * eulerFunction (q ^ 3) ^ 2 * eulerFunction (q ^ 6) ^ 2 *
            eulerFunction (q ^ 18) ^ 6) := by
  set f1 := eulerFunction q
  set f2 := eulerFunction (q ^ 2)
  set f3 := eulerFunction (q ^ 3)
  set f6 := eulerFunction (q ^ 6)
  set f9 := eulerFunction (q ^ 9)
  set f18 := eulerFunction (q ^ 18)
  have n1 : f1 ≠ 0 := eulerFunction_ne_zero h
  have n2 : f2 ≠ 0 := eulerFunction_ne_zero (norm_pow_lt_one h two_ne_zero)
  have n3 : f3 ≠ 0 := eulerFunction_ne_zero (norm_pow_lt_one h (by decide : (3 : ℕ) ≠ 0))
  have n6 : f6 ≠ 0 := eulerFunction_ne_zero (norm_pow_lt_one h (by decide : (6 : ℕ) ≠ 0))
  have n9 : f9 ≠ 0 := eulerFunction_ne_zero (norm_pow_lt_one h (by decide : (9 : ℕ) ≠ 0))
  have n18 : f18 ≠ 0 := eulerFunction_ne_zero (norm_pow_lt_one h (by decide : (18 : ℕ) ≠ 0))
  set u := f9 ^ 2 / f18
  set v := f3 * f18 ^ 2 / (f6 * f9)
  set w := f6 * f9 ^ 2 / (f3 * f18)
  set z := f18 ^ 2 / f9
  have h0 : f1 ^ 2 / f2 = u - 2 * q * v := f1_sq_div_f2_dissection hq h
  have h1 : eulerFunction (omega * q) ^ 2 / eulerFunction ((omega * q) ^ 2) =
      u - 2 * (omega * q) * v := by
    have := f1_sq_div_f2_dissection (mul_ne_zero omega_ne_zero hq) (norm_omega_mul h)
    simpa only [u, v, f3, f6, f9, f18, omega_pow_three_mul 1, omega_pow_three_mul 2,
      omega_pow_three_mul 3, omega_pow_three_mul 6] using this
  have h2 : eulerFunction (omega ^ 2 * q) ^ 2 / eulerFunction ((omega ^ 2 * q) ^ 2) =
      u - 2 * (omega ^ 2 * q) * v := by
    have := f1_sq_div_f2_dissection (mul_ne_zero (pow_ne_zero 2 omega_ne_zero) hq)
      (norm_omega_sq_mul h)
    simpa only [u, v, f3, f6, f9, f18, omega_sq_pow_three_mul 1, omega_sq_pow_three_mul 2,
      omega_sq_pow_three_mul 3, omega_sq_pow_three_mul 6] using this
  have hprod1 : f1 * eulerFunction (omega * q) * eulerFunction (omega ^ 2 * q) * f9 = f3 ^ 4 :=
    euler_prod_omega h
  have hprod2 : f2 * eulerFunction ((omega * q) ^ 2) *
      eulerFunction ((omega ^ 2 * q) ^ 2) * f18 = f6 ^ 4 := by
    have hp := euler_prod_omega (norm_pow_lt_one h two_ne_zero)
    have e1 : (omega * q) ^ 2 = omega ^ 2 * q ^ 2 := by ring
    have e2 : (omega ^ 2 * q) ^ 2 = omega * q ^ 2 := by
      calc (omega ^ 2 * q) ^ 2 = omega ^ 3 * omega * q ^ 2 := by ring
        _ = omega * q ^ 2 := by rw [omega_primitive.pow_eq_one, one_mul]
    have e3 : (q ^ 2) ^ 9 = q ^ 18 := by rw [← pow_mul]
    have e4 : (q ^ 2) ^ 3 = q ^ 6 := by rw [← pow_mul]
    rw [e1, e2]
    rw [e3, e4] at hp
    change eulerFunction (q ^ 2) * eulerFunction (omega ^ 2 * q ^ 2) *
        eulerFunction (omega * q ^ 2) * eulerFunction (q ^ 18) = eulerFunction (q ^ 6) ^ 4
    linear_combination hp
  have hcub : u ^ 3 - 8 * q ^ 3 * v ^ 3 = f3 ^ 8 * f18 / (f6 ^ 4 * f9 ^ 2) := by
    have hmul : (u - 2 * q * v) * (u - 2 * (omega * q) * v) *
        (u - 2 * (omega ^ 2 * q) * v) = u ^ 3 - 8 * q ^ 3 * v ^ 3 := by
      have hp := prod_omega_cube u (-(2 * q * v))
      linear_combination hp
    rw [← hmul, ← h0, ← h1, ← h2]
    set d1 := eulerFunction ((omega * q) ^ 2)
    set d2 := eulerFunction ((omega ^ 2 * q) ^ 2)
    have n2a : d1 ≠ 0 := eulerFunction_ne_zero (norm_pow_lt_one (norm_omega_mul h) two_ne_zero)
    have n2b : d2 ≠ 0 := eulerFunction_ne_zero (norm_pow_lt_one (norm_omega_sq_mul h) two_ne_zero)
    have hlhs : (f1 ^ 2 / f2) *
        (eulerFunction (omega * q) ^ 2 / d1) *
        (eulerFunction (omega ^ 2 * q) ^ 2 / d2) *
        (f2 * d1 * d2 * f6 ^ 4 * f9 ^ 2) =
        (f1 * eulerFunction (omega * q) * eulerFunction (omega ^ 2 * q) * f9) ^ 2 * f6 ^ 4 := by
      field_simp [n2, n2a, n2b]
    have hrhs : f3 ^ 8 * f18 / (f6 ^ 4 * f9 ^ 2) *
        (f2 * d1 * d2 * f6 ^ 4 * f9 ^ 2) =
        f3 ^ 8 * (f2 * d1 * d2 * f18) := by
      field_simp [n6, n9]
    apply mul_right_cancel₀ (show f2 * d1 * d2 * f6 ^ 4 * f9 ^ 2 ≠ 0 by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero n2 n2a) n2b)
        (pow_ne_zero 4 n6)) (pow_ne_zero 2 n9))
    rw [hlhs, hrhs, hprod1, hprod2]
    ring
  have hpsi : f2 ^ 2 / f1 = w + q * z := f2_sq_div_f1_dissection h
  have hquot : f2 ^ 3 / f1 ^ 3 = (w + q * z) / (u - 2 * q * v) := by
    rw [← hpsi, ← h0]; field_simp
  have hnum : (w + q * z) * (u ^ 2 + 2 * q * u * v + 4 * q ^ 2 * v ^ 2) =
      f6 / f3 * (u ^ 3 - 8 * q ^ 3 * v ^ 3) + 3 * q * f9 ^ 3 +
        6 * q ^ 2 * (f3 * f18 ^ 3 / f6) +
        12 * q ^ 3 * (f3 ^ 2 * f18 ^ 6 / (f6 ^ 2 * f9 ^ 3)) := by
    simp only [u, v, w, z]; field_simp; ring
  have hfact : (u - 2 * q * v) * (u ^ 2 + 2 * q * u * v + 4 * q ^ 2 * v ^ 2) =
      u ^ 3 - 8 * q ^ 3 * v ^ 3 := by ring
  have hne_uv : u - 2 * q * v ≠ 0 := by rw [← h0]; exact div_ne_zero (pow_ne_zero 2 n1) n2
  have hmain : f2 ^ 3 / f1 ^ 3 * (u ^ 3 - 8 * q ^ 3 * v ^ 3) =
      f6 / f3 * (u ^ 3 - 8 * q ^ 3 * v ^ 3) + 3 * q * f9 ^ 3 +
        6 * q ^ 2 * (f3 * f18 ^ 3 / f6) +
        12 * q ^ 3 * (f3 ^ 2 * f18 ^ 6 / (f6 ^ 2 * f9 ^ 3)) := by
    calc f2 ^ 3 / f1 ^ 3 * (u ^ 3 - 8 * q ^ 3 * v ^ 3)
        = (w + q * z) / (u - 2 * q * v) *
            ((u - 2 * q * v) * (u ^ 2 + 2 * q * u * v + 4 * q ^ 2 * v ^ 2)) := by
          rw [hquot, hfact]
      _ = (w + q * z) * (u ^ 2 + 2 * q * u * v + 4 * q ^ 2 * v ^ 2) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hne_uv]
      _ = _ := hnum
  rw [hcub] at hmain
  have hmul_both := congrArg (fun x : ℂ => x * (f1 ^ 3 * f6 ^ 4 * f9 ^ 3)) hmain
  have hlhs_eq : f2 ^ 3 / f1 ^ 3 * (f3 ^ 8 * f18 / (f6 ^ 4 * f9 ^ 2)) *
      (f1 ^ 3 * f6 ^ 4 * f9 ^ 3) = f2 ^ 3 * f3 ^ 8 * f9 * f18 := by
    field_simp [n1, n6, n9]
  have hrhs_eq : (f6 / f3 * (f3 ^ 8 * f18 / (f6 ^ 4 * f9 ^ 2)) + 3 * q * f9 ^ 3 +
        6 * q ^ 2 * (f3 * f18 ^ 3 / f6) +
        12 * q ^ 3 * (f3 ^ 2 * f18 ^ 6 / (f6 ^ 2 * f9 ^ 3))) *
      (f1 ^ 3 * f6 ^ 4 * f9 ^ 3) =
      f1 ^ 3 * (f3 ^ 7 * f6 * f9 * f18 + 3 * q * f6 ^ 4 * f9 ^ 6 +
        6 * q ^ 2 * f3 * f6 ^ 3 * f9 ^ 3 * f18 ^ 3 +
        12 * q ^ 3 * f3 ^ 2 * f6 ^ 2 * f18 ^ 6) := by
    field_simp [n3, n6, n9]
  rw [hlhs_eq, hrhs_eq] at hmul_both
  exact hmul_both

private lemma represents_const_nat (k : ℕ) : Represents (k : ℤ⟦X⟧) (fun _ => (k : ℂ)) := by
  simpa using represents_const (k : ℤ)

end regularTripartitionComplete

open regularTripartitionComplete one_div_f1_pow_four_eight_twelve_two_dissection in
/-- **Toh's 3-dissection of $f_2^3 / f_1^3$.** For $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$ be the Euler product, an integer power series in $q$. Then
$$
f_2^3 f_3^8 f_9 f_{18} = f_1^3 \bigl(f_3^7 f_6 f_9 f_{18} + 3q f_6^4 f_9^6 +
6q^2 f_3 f_6^3 f_9^3 f_{18}^3 + 12q^3 f_3^2 f_6^2 f_{18}^6\bigr).
$$

Since each $f_k$ has constant term $1$ and so is invertible, this is the identity
$f_2^3/f_1^3 = f_6/f_3 + 3q f_6^4 f_9^5/(f_3^8 f_{18}) + 6q^2 f_6^3 f_9^2 f_{18}^2/f_3^7 +
12q^3 f_6^2 f_{18}^5/(f_3^6 f_9)$ with both sides multiplied by $f_1^3 f_3^8 f_9 f_{18}$.

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Lemma 1, eq. (3) (`integers-2024-A86-lem-1`). -/
public theorem f2_cube_div_f1_cube_three_dissection :
    𝔣 2 ^ 3 * 𝔣 3 ^ 8 * 𝔣 9 * 𝔣 18 =
      𝔣 1 ^ 3 * (𝔣 3 ^ 7 * 𝔣 6 * 𝔣 9 * 𝔣 18 + 3 * X * 𝔣 6 ^ 4 * 𝔣 9 ^ 6 +
        6 * X ^ 2 * 𝔣 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3 +
        12 * X ^ 3 * 𝔣 3 ^ 2 * 𝔣 6 ^ 2 * 𝔣 18 ^ 6) := by
  have h1 := represents_euler 1 one_ne_zero
  simp only [pow_one] at h1
  have h2 := represents_euler 2 two_ne_zero
  have h3 := represents_euler 3 (by decide)
  have h6 := represents_euler 6 (by decide)
  have h9 := represents_euler 9 (by decide)
  have h18 := represents_euler 18 (by decide)
  have hx := represents_X
  have hlhs := (((h2.pow 3).mul (h3.pow 8)).mul h9).mul h18
  have t0 := (((h3.pow 7).mul h6).mul h9).mul h18
  have t1 := (((represents_const_nat 3).mul hx).mul (h6.pow 4)).mul (h9.pow 6)
  have t2 := ((((((represents_const_nat 6).mul (hx.pow 2)).mul h3).mul (h6.pow 3)).mul
    (h9.pow 3)).mul (h18.pow 3))
  have t3 := (((((represents_const_nat 12).mul (hx.pow 3)).mul (h3.pow 2)).mul
    (h6.pow 2)).mul (h18.pow 6))
  have hrhs := (h1.pow 3).mul (((t0.add t1).add t2).add t3)
  exact hlhs.eq_of_eval hrhs (fun _ => analytic_f2_cube_div_f1_cube)

/-! ## The 3-dissection of 3-regular tripartitions -/

namespace regularTripartitionComplete

/-- Generating function for `ℓ`-regular partitions: `f₁ · L_ℓ = f_ℓ`. -/
private lemma qEulerProduct_one_mul_lRegular (ℓ : ℕ) (hℓ : 0 < ℓ) :
    𝔣 1 * lRegularPartitionSeries ℤ ℓ = 𝔣 ℓ := by
  have hparts : HasProd (fun i : ℕ => ∑ j ∈ Finset.range ℓ, (X : ℤ⟦X⟧) ^ ((i + 1) * j))
      (lRegularPartitionSeries ℤ ℓ) := by
    have hser : lRegularPartitionSeries ℤ ℓ =
        PowerSeries.mk fun n => ((Nat.Partition.countRestricted n ℓ).card : ℤ) := by
      ext n
      rw [coeff_lRegularPartitionSeries, coeff_mk, lRegularPartitionCount]
      exact_mod_cast Nat.Partition.card_restricted_eq_card_countRestricted n hℓ
    rw [hser]
    exact Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := ℓ) hℓ
  have hprod := (WithPiTopology.hasProd_one_sub_X_pow ℤ).mul hparts
  rw [qEulerProduct_one, qEulerProduct]
  refine (hprod.congr_fun fun i => ?_).tprod_eq.symm
  have hgeom : (1 - (X : ℤ⟦X⟧) ^ (i + 1)) * ∑ j ∈ Finset.range ℓ, (X ^ (i + 1)) ^ j =
      1 - (X ^ (i + 1)) ^ ℓ := by
    have := geom_sum_mul_neg ((X : ℤ⟦X⟧) ^ (i + 1)) ℓ
    linear_combination this
  have hsum : ∑ j ∈ Finset.range ℓ, (X : ℤ⟦X⟧) ^ ((i + 1) * j) =
      ∑ j ∈ Finset.range ℓ, ((X : ℤ⟦X⟧) ^ (i + 1)) ^ j :=
    Finset.sum_congr rfl fun j _ => by rw [← pow_mul]
  rw [hsum, hgeom, mul_comm ℓ (i + 1), pow_mul]

/-- Generating function for `ℓ`-regular tripartitions: `f₁³ · ∑ T_ℓ(n) qⁿ = f_ℓ³`. -/
private lemma qEulerProduct_cube_mul_tripartition (ℓ : ℕ) (hℓ : 0 < ℓ) :
    𝔣 1 ^ 3 * PowerSeries.mk (fun n => (regularTripartitionCount ℓ n : ℤ)) = 𝔣 ℓ ^ 3 := by
  have hser : PowerSeries.mk (fun n => (regularTripartitionCount ℓ n : ℤ)) =
      lRegularPartitionSeries ℤ ℓ ^ 3 := by
    ext n
    rw [coeff_mk, coeff_lRegularPartitionSeries_pow,
      regularTripartitionCount_eq_tripleRegularPartitionCount, tripleRegularPartitionCount]
  rw [hser, ← mul_pow, qEulerProduct_one_mul_lRegular ℓ hℓ]

/-- A power series with constant coefficient `1` is a unit and can be cancelled on the left. -/
private lemma cancel_of_constantCoeff_one {R : Type*} [CommRing R] {U A B : R⟦X⟧}
    (hU : constantCoeff U = 1) (h : U * A = U * B) : A = B := by
  have hu : IsUnit U := (PowerSeries.isUnit_iff_constantCoeff).mpr (by rw [hU]; exact isUnit_one)
  exact hu.mul_left_cancel h

private lemma constantCoeff_qEulerProduct_pow (k m : ℕ) (hk : 1 ≤ k) :
    constantCoeff (𝔣 k ^ m) = 1 := by
  rw [map_pow, constantCoeff_qEulerProduct hk, one_pow]

/-- `qEulerProduct (d * k) = expand d (qEulerProduct k)` for `d ≠ 0`, `k ≠ 0`. -/
private lemma qEulerProduct_mul_eq_expand {d k : ℕ} (hd : d ≠ 0) (hk : k ≠ 0) :
    𝔣 (d * k) = PowerSeries.expand d hd (𝔣 k) := by
  rw [qEulerProduct_eq_expand (d * k) (mul_ne_zero hd hk), qEulerProduct_eq_expand k hk]
  ext n
  by_cases hdk : d * k ∣ n
  · obtain ⟨m, rfl⟩ := hdk
    rw [coeff_expand_mul _ (mul_ne_zero hd hk),
      show d * k * m = d * (k * m) by ring, coeff_expand_mul _ hd, coeff_expand_mul _ hk]
  · rw [coeff_expand_of_not_dvd _ (mul_ne_zero hd hk) _ hdk]
    by_cases hdvd : d ∣ n
    · obtain ⟨m, rfl⟩ := hdvd
      rw [coeff_expand_mul _ hd,
        coeff_expand_of_not_dvd _ hk _ (fun ⟨r, hr⟩ => hdk ⟨r, by rw [hr]; ring⟩)]
    · rw [coeff_expand_of_not_dvd _ hd _ hdvd]

/-- Clean extraction of the `d*n + r` slice of `expand d D * F`. -/
private lemma coeff_expand_mul_extract {R : Type*} [CommRing R] {d : ℕ} (hd : d ≠ 0) (r : ℕ)
    (hr : r < d) (D F : R⟦X⟧) (n : ℕ) :
    coeff (d * n + r) (PowerSeries.expand d hd D * F) =
      coeff n (D * PowerSeries.mk (fun m => coeff (d * m + r) F)) := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : (Finset.range (n + 1)).image (fun a => d * a) ⊆ Finset.range (d * n + r + 1) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
    rw [Finset.mem_range] at ha ⊢
    nlinarith
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hdpos h)]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    dsimp only
    have hle : d * a ≤ d * n := Nat.mul_le_mul_left d (by omega)
    rw [coeff_expand_mul _ hd, coeff_mk, Nat.add_comm (d * n) r, Nat.add_sub_assoc hle,
      Nat.add_comm r, ← Nat.mul_sub_left_distrib]
  · intro i hi hnot
    have hndvd : ¬ d ∣ i := by
      intro ⟨a, ha⟩
      apply hnot
      rw [Finset.mem_image]
      refine ⟨a, ?_, ha.symm⟩
      rw [Finset.mem_range] at hi ⊢
      nlinarith
    rw [coeff_expand_of_not_dvd _ hd _ hndvd, zero_mul]

/-- Over a commutative ring, if `D(X³) F(X) = N₀(X³) + X N₁(X³) + X² N₂(X³)`, then for
`r = 0, 1, 2` the series with coefficients `[X^(3n + r)] F` multiplied by `D` equals `Nᵣ`.
No invertibility assumption on `D` is needed. -/
public lemma extract_three_slices {R : Type*} [CommRing R] {D F N0 N1 N2 : R⟦X⟧}
    (h : PowerSeries.expand 3 (by decide) D * F =
      PowerSeries.expand 3 (by decide) N0 + X * PowerSeries.expand 3 (by decide) N1 +
        X ^ 2 * PowerSeries.expand 3 (by decide) N2) :
    D * PowerSeries.mk (fun n => coeff (3 * n) F) = N0 ∧
      D * PowerSeries.mk (fun n => coeff (3 * n + 1) F) = N1 ∧
      D * PowerSeries.mk (fun n => coeff (3 * n + 2) F) = N2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    have hc := congrArg (coeff (3 * n)) h
    have hex := coeff_expand_mul_extract (by decide : (3 : ℕ) ≠ 0) 0 (by decide) D F n
    simp only [add_zero] at hex
    rw [hex, map_add, map_add, coeff_expand_mul _ (by decide)] at hc
    have h1 : coeff (3 * n) (X * PowerSeries.expand 3 (by decide) N1) = 0 := by
      cases n with
      | zero => simp
      | succ m =>
        rw [show 3 * (m + 1) = (3 * m + 2) + 1 by ring, coeff_succ_X_mul,
          coeff_expand_of_not_dvd _ (by decide) _ (by omega)]
    have h2 : coeff (3 * n) (X ^ 2 * PowerSeries.expand 3 (by decide) N2) = 0 := by
      cases n with
      | zero => simp [pow_two, mul_assoc]
      | succ m =>
        rw [show 3 * (m + 1) = (3 * m + 1) + 2 by ring, coeff_X_pow_mul']
        simp only [show 2 ≤ 3 * m + 1 + 2 by omega, ↓reduceIte,
          show (3 * m + 1 + 2) - 2 = 3 * m + 1 by omega]
        exact coeff_expand_of_not_dvd _ (by decide) _ (by omega)
    rw [h1, h2, add_zero, add_zero] at hc
    exact hc
  · ext n
    have hc := congrArg (coeff (3 * n + 1)) h
    rw [coeff_expand_mul_extract (by decide) 1 (by decide), map_add, map_add,
      coeff_succ_X_mul] at hc
    have h0 : coeff (3 * n + 1) (PowerSeries.expand 3 (by decide) N0) = 0 :=
      coeff_expand_of_not_dvd _ (by decide) _ (by omega)
    have h1 : coeff (3 * n) (PowerSeries.expand 3 (by decide) N1) = coeff n N1 :=
      coeff_expand_mul 3 (by decide) N1 n
    have h2 : coeff (3 * n + 1) (X ^ 2 * PowerSeries.expand 3 (by decide) N2) = 0 := by
      cases n with
      | zero =>
        rw [mul_zero, zero_add, coeff_X_pow_mul']
        simp
      | succ m =>
        rw [coeff_X_pow_mul']
        simp only [show 2 ≤ 3 * (m + 1) + 1 by omega, ↓reduceIte,
          show 3 * (m + 1) + 1 - 2 = 3 * m + 2 by omega]
        exact coeff_expand_of_not_dvd _ (by decide) _ (by omega)
    rw [h0, h1, h2, zero_add, add_zero] at hc
    exact hc
  · ext n
    have hc := congrArg (coeff (3 * n + 2)) h
    rw [coeff_expand_mul_extract (by decide) 2 (by decide), map_add, map_add] at hc
    have h0 : coeff (3 * n + 2) (PowerSeries.expand 3 (by decide) N0) = 0 :=
      coeff_expand_of_not_dvd _ (by decide) _ (by omega)
    have h1 : coeff (3 * n + 2) (X * PowerSeries.expand 3 (by decide) N1) = 0 := by
      rw [show 3 * n + 2 = (3 * n + 1) + 1 by ring, coeff_succ_X_mul,
        coeff_expand_of_not_dvd _ (by decide) _ (by omega)]
    have h2 : coeff (3 * n + 2) (X ^ 2 * PowerSeries.expand 3 (by decide) N2) = coeff n N2 := by
      rw [coeff_X_pow_mul']
      simp only [show 2 ≤ 3 * n + 2 by omega, ↓reduceIte,
        show 3 * n + 2 - 2 = 3 * n by omega]
      exact coeff_expand_mul 3 (by decide) N2 n
    rw [h0, h1, h2, zero_add, zero_add] at hc
    exact hc

end regularTripartitionComplete

open regularTripartitionComplete in
/-- **The 3-dissection of the generating function of 3-regular tripartitions.** Let $T_3(n)$ be
the number of $3$-regular tripartitions of $n$, and for $k \ge 1$ let
$f_k = \prod_{m \ge 1} (1 - q^{km})$ be the Euler product. Then, as integer power series in $q$,
$$
f_1^{11} f_2^4 f_3^3 f_6^6 \sum_{n \ge 0} T_3(3n) q^n =
f_2^6 f_3^{18} + 8q f_1^3 f_2^3 f_3^9 f_6^9 + 16q^2 f_1^6 f_6^{18},
$$
$$
f_1^{10} f_2^2 f_6^3 \sum_{n \ge 0} T_3(3n + 1) q^n = 3 f_2^3 f_3^{12} + 12q f_1^3 f_3^3 f_6^9
$$
and
$$
f_1^9 \sum_{n \ge 0} T_3(3n + 2) q^n = 9 f_3^9.
$$

Since each $f_k$ has constant term $1$ and so is invertible, these are the identities
$\sum T_3(3n) q^n = f_2^2 f_3^{15}/(f_1^{11} f_6^6) + 8q f_3^6 f_6^3/(f_1^8 f_2) +
16q^2 f_6^{12}/(f_1^5 f_2^4 f_3^3)$,
$\sum T_3(3n + 1) q^n = 3 f_2 f_3^{12}/(f_1^{10} f_6^3) + 12q f_3^3 f_6^6/(f_1^7 f_2^2)$ and
$\sum T_3(3n + 2) q^n = 9 f_3^9/f_1^9$ with the denominators cleared.

Source: Mohammed L. Nadji and Moussa Ahmia, *Congruences for l-Regular Tripartitions for
l in {2,3}*, INTEGERS 24 (2024), Article A86, Theorem 4, eqs. (49)–(51)
(`integers-2024-A86-thm-4`). -/
public theorem regularTripartitionCount_three_three_dissection :
    𝔣 1 ^ 11 * 𝔣 2 ^ 4 * 𝔣 3 ^ 3 * 𝔣 6 ^ 6 *
          PowerSeries.mk (fun n => (regularTripartitionCount 3 (3 * n) : ℤ)) =
        𝔣 2 ^ 6 * 𝔣 3 ^ 18 + 8 * X * 𝔣 1 ^ 3 * 𝔣 2 ^ 3 * 𝔣 3 ^ 9 * 𝔣 6 ^ 9 +
          16 * X ^ 2 * 𝔣 1 ^ 6 * 𝔣 6 ^ 18 ∧
      𝔣 1 ^ 10 * 𝔣 2 ^ 2 * 𝔣 6 ^ 3 *
          PowerSeries.mk (fun n => (regularTripartitionCount 3 (3 * n + 1) : ℤ)) =
        3 * 𝔣 2 ^ 3 * 𝔣 3 ^ 12 + 12 * X * 𝔣 1 ^ 3 * 𝔣 3 ^ 3 * 𝔣 6 ^ 9 ∧
      𝔣 1 ^ 9 * PowerSeries.mk (fun n => (regularTripartitionCount 3 (3 * n + 2) : ℤ)) =
        9 * 𝔣 3 ^ 9 := by
  set F : ℤ⟦X⟧ := PowerSeries.mk (fun n => (regularTripartitionCount 3 n : ℤ))
  have hgf : 𝔣 1 ^ 3 * F = 𝔣 3 ^ 3 := qEulerProduct_cube_mul_tripartition 3 (by decide)
  have hdis := one_div_f1_cube_three_dissection.2
  have hmul : 𝔣 1 ^ 3 * (𝔣 3 ^ 11 * 𝔣 6 ^ 4 * 𝔣 9 ^ 3 * 𝔣 18 ^ 6 * F) =
      𝔣 1 ^ 3 * (𝔣 6 ^ 6 * 𝔣 9 ^ 18 + 3 * X * 𝔣 3 * 𝔣 6 ^ 5 * 𝔣 9 ^ 15 * 𝔣 18 ^ 3 +
        9 * X ^ 2 * 𝔣 3 ^ 2 * 𝔣 6 ^ 4 * 𝔣 9 ^ 12 * 𝔣 18 ^ 6 +
        8 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3 * 𝔣 9 ^ 9 * 𝔣 18 ^ 9 +
        12 * X ^ 4 * 𝔣 3 ^ 4 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 12 +
        16 * X ^ 6 * 𝔣 3 ^ 6 * 𝔣 18 ^ 18) := by
    calc 𝔣 1 ^ 3 * (𝔣 3 ^ 11 * 𝔣 6 ^ 4 * 𝔣 9 ^ 3 * 𝔣 18 ^ 6 * F)
        = (𝔣 1 ^ 3 * F) * 𝔣 3 ^ 11 * 𝔣 6 ^ 4 * 𝔣 9 ^ 3 * 𝔣 18 ^ 6 := by ring
      _ = 𝔣 3 ^ 14 * 𝔣 6 ^ 4 * 𝔣 9 ^ 3 * 𝔣 18 ^ 6 := by rw [hgf]; ring
      _ = _ := hdis
  have hcancel := cancel_of_constantCoeff_one (constantCoeff_qEulerProduct_pow 1 3 le_rfl) hmul
  have he3 : 𝔣 3 = PowerSeries.expand 3 (by decide) (𝔣 1) :=
    qEulerProduct_mul_eq_expand (d := 3) (k := 1) (by decide) one_ne_zero
  have he6 : 𝔣 6 = PowerSeries.expand 3 (by decide) (𝔣 2) :=
    qEulerProduct_mul_eq_expand (d := 3) (k := 2) (by decide) two_ne_zero
  have he9 : 𝔣 9 = PowerSeries.expand 3 (by decide) (𝔣 3) :=
    qEulerProduct_mul_eq_expand (d := 3) (k := 3) (by decide) (by decide)
  have he18 : 𝔣 18 = PowerSeries.expand 3 (by decide) (𝔣 6) :=
    qEulerProduct_mul_eq_expand (d := 3) (k := 6) (by decide) (by decide)
  have heX3 : (X : ℤ⟦X⟧) ^ 3 = PowerSeries.expand 3 (by decide) X := by
    simp [expand_X]
  have heX6 : (X : ℤ⟦X⟧) ^ 6 = PowerSeries.expand 3 (by decide) (X ^ 2) := by
    simp [map_pow, expand_X, ← pow_mul]
  have hexp : PowerSeries.expand 3 (by decide) (𝔣 1 ^ 11 * 𝔣 2 ^ 4 * 𝔣 3 ^ 3 * 𝔣 6 ^ 6) * F =
      PowerSeries.expand 3 (by decide)
          (𝔣 2 ^ 6 * 𝔣 3 ^ 18 + 8 * X * 𝔣 1 ^ 3 * 𝔣 2 ^ 3 * 𝔣 3 ^ 9 * 𝔣 6 ^ 9 +
            16 * X ^ 2 * 𝔣 1 ^ 6 * 𝔣 6 ^ 18) +
        X * PowerSeries.expand 3 (by decide)
          (3 * 𝔣 1 * 𝔣 2 ^ 5 * 𝔣 3 ^ 15 * 𝔣 6 ^ 3 +
            12 * X * 𝔣 1 ^ 4 * 𝔣 2 ^ 2 * 𝔣 3 ^ 6 * 𝔣 6 ^ 12) +
        X ^ 2 * PowerSeries.expand 3 (by decide) (9 * 𝔣 1 ^ 2 * 𝔣 2 ^ 4 * 𝔣 3 ^ 12 * 𝔣 6 ^ 6) := by
    simp only [map_add, map_mul, map_pow, map_ofNat, ← he3, ← he6, ← he9, ← he18, ← heX3, ← heX6]
    linear_combination hcancel
  obtain ⟨h0, h1, h2⟩ := extract_three_slices hexp
  have hc0 : (fun n => coeff (3 * n) F) = fun n => (regularTripartitionCount 3 (3 * n) : ℤ) := by
    ext n; simp [F]
  have hc1 : (fun n => coeff (3 * n + 1) F) =
      fun n => (regularTripartitionCount 3 (3 * n + 1) : ℤ) := by
    ext n; simp [F]
  have hc2 : (fun n => coeff (3 * n + 2) F) =
      fun n => (regularTripartitionCount 3 (3 * n + 2) : ℤ) := by
    ext n; simp [F]
  simp only [hc0, hc1, hc2] at h0 h1 h2
  refine ⟨h0, ?_, ?_⟩
  · apply cancel_of_constantCoeff_one
      (show constantCoeff (𝔣 1 * 𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 6 ^ 3) = 1 by
        simp only [map_mul, constantCoeff_qEulerProduct_pow, constantCoeff_qEulerProduct,
          show 1 ≤ 1 by decide, show 1 ≤ 2 by decide, show 1 ≤ 3 by decide,
          show 1 ≤ 6 by decide, mul_one])
    linear_combination h1
  · apply cancel_of_constantCoeff_one
      (show constantCoeff (𝔣 1 ^ 2 * 𝔣 2 ^ 4 * 𝔣 3 ^ 3 * 𝔣 6 ^ 6) = 1 by
        simp only [map_mul, constantCoeff_qEulerProduct_pow,
          show 1 ≤ 1 by decide, show 1 ≤ 2 by decide, show 1 ≤ 3 by decide,
          show 1 ≤ 6 by decide, mul_one])
    linear_combination h2

end

end MetaMathlibExt
