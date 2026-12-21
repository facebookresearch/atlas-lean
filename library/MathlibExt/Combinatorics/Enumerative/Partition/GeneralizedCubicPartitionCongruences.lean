/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.GeneralizedCubicPartition
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.SpecialFunctions.QPochhammer
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientSixNineIdentity
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanOneTwo
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPhiDissection
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProductSum
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi
import MathlibExt.NumberTheory.ModularForms.QParamProduct

/-!
# Congruences for generalized cubic partitions at $c = p - 6$

We establish the remaining prime congruences of Guadalupe (2025) for the generalized cubic
partition counts $a_c(n)$, namely the isolated congruences $a_3(7n + 4) \equiv 0 \pmod{7}$ and
$a_5(11n + 10) \equiv 0 \pmod{11}$ as well as the general family
$a_{p-6}\bigl(pn + 13(p^2 - 1)/24\bigr) \equiv 0 \pmod{p}$ for primes $p \ge 7$ with
$p \equiv 3, 7 \pmod{8}$.

The proof reduces $1/(f_1 f_2^{p-7})$ modulo $p$ to $(f_2^7 / f_1) / f_{2p}$ and expands its
$3$-dilated numerator $f_6^7 / f_3$ via the cubic eta-quotient identity
$f_3 f_6^4 f_{12} = f_4^3 f_9^3 - q^3 f_1^3 f_{36}^3$. Substituting $q \mapsto -q$ turns
$f_6^7 / f_3$ into a sum of products of Jacobi cubes with quadratic exponent forms
$(4u+2)^2 + (6v+3)^2$ and $(2u+1)^2 + (12v+6)^2$. For a prime $p \equiv 3 \pmod{4}$, either sum
can vanish modulo $p$ only if both quantities being squared are zero modulo $p$.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

namespace generalizedCubicPartitionCongruences

open QPochhammer

local notation "𝔣" => qEulerProduct

private lemma norm_pow_lt {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq hk

private lemma euler_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : eulerFunction q ≠ 0 := by
  rw [eulerFunction_eq_tprod hq]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n he
    have he' : q ^ (n + 1) = 1 := by linear_combination -he
    have hn := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
    rwa [← norm_pow, he', norm_one, lt_self_iff_false] at hn
  · simpa [pow_succ, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right ‖q‖

private lemma diag_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : qPochhammerInfRaw q q ≠ 0 := by
  rw [qPochhammerInfRaw_eq_eulerFunction hq]
  exact euler_ne_zero hq

private lemma theta_one_two_formula {x : ℂ} (hx : ‖x‖ < 1) :
    ramanujanThetaRaw x (x ^ 2) =
      qPochhammerInfRaw (x ^ 2) (x ^ 2) * qPochhammerInfRaw (x ^ 3) (x ^ 3) ^ 2 /
        (qPochhammerInfRaw x x * qPochhammerInfRaw (x ^ 6) (x ^ 6)) := by
  have h₂ := norm_pow_lt hx two_ne_zero
  have h₃ := norm_pow_lt hx (by decide : (3 : ℕ) ≠ 0)
  have h₆ := norm_pow_lt hx (by decide : (6 : ℕ) ≠ 0)
  have h₁ := ramanujanTheta_one_two hx
  have hdiag : ramanujanThetaRaw (-x ^ 3) (-x ^ 3) =
      qPochhammerInfRaw (x ^ 6) (x ^ 6) * qPochhammerInfRaw (x ^ 3) (x ^ 6) ^ 2 := by
    have he : (-x ^ 3) * (-x ^ 3) = x ^ 6 := by ring
    rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (he ▸ h₆), he, neg_neg, mul_assoc, ← sq]
  have hsplit₃ : qPochhammerInfRaw (x ^ 3) (x ^ 3) =
      qPochhammerInfRaw (x ^ 3) (x ^ 6) * qPochhammerInfRaw (x ^ 6) (x ^ 6) := by
    have h := qPochhammerInfRaw_split (x ^ 3) (x ^ 3) h₃ 2
    rw [Fin.prod_univ_two] at h
    change _ = qPochhammerInfRaw (x ^ 3 * (x ^ 3) ^ 0) ((x ^ 3) ^ 2) *
      qPochhammerInfRaw (x ^ 3 * (x ^ 3) ^ 1) ((x ^ 3) ^ 2) at h
    rw [pow_zero, mul_one, pow_one, ← sq, ← pow_mul, show 3 * 2 = 6 by decide] at h
    exact h
  have hχ := (ramanujan_psi_f_chi_eq_qPochhammer x hx).2.2.2
  have n₁ := diag_ne_zero hx
  have n₂ := diag_ne_zero h₂
  have n₆ := diag_ne_zero h₆
  rw [hdiag, hχ] at h₁
  have h₁' : ramanujanThetaRaw x (x ^ 2) * qPochhammerInfRaw x x =
      qPochhammerInfRaw (x ^ 2) (x ^ 2) * qPochhammerInfRaw (x ^ 6) (x ^ 6) *
        qPochhammerInfRaw (x ^ 3) (x ^ 6) ^ 2 := by
    rw [← mul_div_assoc, div_eq_iff n₂] at h₁
    linear_combination h₁
  rw [eq_div_iff (mul_ne_zero n₁ n₆), hsplit₃]
  linear_combination qPochhammerInfRaw (x ^ 6) (x ^ 6) * h₁'

private lemma theta_neg_one_two {x : ℂ} (hx : ‖x‖ < 1) :
    ramanujanThetaRaw (-x) (-x ^ 2) = qPochhammerInfRaw x x := by
  have h₃ := norm_pow_lt hx (by decide : (3 : ℕ) ≠ 0)
  have he : (-x) * (-x ^ 2) = x ^ 3 := by ring
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (he ▸ h₃), he, neg_neg, neg_neg]
  have hsplit : qPochhammerInfRaw x x =
      qPochhammerInfRaw x (x ^ 3) * qPochhammerInfRaw (x ^ 2) (x ^ 3) *
        qPochhammerInfRaw (x ^ 3) (x ^ 3) := by
    simpa [Fin.prod_univ_three, pow_succ', mul_assoc] using qPochhammerInfRaw_split x x hx 3
  rw [hsplit]
  ring

private lemma theta_diag_pos {y : ℂ} (hy : ‖y‖ < 1) :
    ramanujanThetaRaw y y =
      qPochhammerInfRaw (y ^ 2) (y ^ 2) ^ 5 /
        (qPochhammerInfRaw y y ^ 2 * qPochhammerInfRaw (y ^ 4) (y ^ 4) ^ 2) := by
  have hy₂ := norm_pow_lt hy two_ne_zero
  have hy₄ := norm_pow_lt hy (by decide : (4 : ℕ) ≠ 0)
  have he : ‖y * y‖ < 1 := by simpa [← sq] using hy₂
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw he, ← sq,
    (ramanujan_psi_f_chi_eq_qPochhammer y hy).2.2.1]
  have n₁ := diag_ne_zero hy
  have n₄ := diag_ne_zero hy₄
  field_simp

private lemma two_mul_euler_identity {x : ℂ} (hx : ‖x‖ < 1) :
    qPochhammerInfRaw (x ^ 2) (x ^ 2) ^ 3 * qPochhammerInfRaw (x ^ 3) (x ^ 3) ^ 6 *
        qPochhammerInfRaw (x ^ 12) (x ^ 12) ^ 3 +
      qPochhammerInfRaw x x ^ 4 * qPochhammerInfRaw (x ^ 2) (x ^ 2) *
        qPochhammerInfRaw (x ^ 3) (x ^ 3) ^ 2 * qPochhammerInfRaw (x ^ 6) (x ^ 6) ^ 2 *
        qPochhammerInfRaw (x ^ 12) (x ^ 12) ^ 3 -
      2 * qPochhammerInfRaw x x ^ 2 * qPochhammerInfRaw (x ^ 4) (x ^ 4) *
        qPochhammerInfRaw (x ^ 6) (x ^ 6) ^ 9 = 0 := by
  have hx₂ := norm_pow_lt hx two_ne_zero
  have hx₃ := norm_pow_lt hx (by decide : (3 : ℕ) ≠ 0)
  have hx₄ := norm_pow_lt hx (by decide : (4 : ℕ) ≠ 0)
  have hx₆ := norm_pow_lt hx (by decide : (6 : ℕ) ≠ 0)
  have hx₁₂ := norm_pow_lt hx (by decide : (12 : ℕ) ≠ 0)
  have h := ramanujanTheta_mul_add_mul_neg (a := x) (b := x ^ 2) (c := x) (d := x ^ 2) rfl
    (by simpa [← pow_succ'] using hx₃)
  have h₁₂ := theta_one_two_formula hx
  have hneg := theta_neg_one_two hx
  have h₂₄ := theta_one_two_formula hx₂
  have h₃₃ := theta_diag_pos hx₃
  simp only [← pow_mul] at h₂₄ h₃₃
  norm_num at h₂₄ h₃₃
  rw [show x * x = x ^ 2 by ring, show x ^ 2 * x ^ 2 = x ^ 4 by ring,
    show x * x ^ 2 = x ^ 3 by ring, show x ^ 2 * x = x ^ 3 by ring] at h
  rw [h₁₂, hneg, h₂₄, h₃₃] at h
  have n₁ := diag_ne_zero hx
  have n₂ := diag_ne_zero hx₂
  have n₃ := diag_ne_zero hx₃
  have n₄ := diag_ne_zero hx₄
  have n₆ := diag_ne_zero hx₆
  have n₁₂ := diag_ne_zero hx₁₂
  field_simp at h
  linear_combination h

private lemma six_cube_nine_six_cleared {q : ℂ} (hq : ‖q‖ < 1) :
    q ^ 3 * qPochhammerInfRaw (q ^ 3) (q ^ 3) ^ 4 * qPochhammerInfRaw (q ^ 18) (q ^ 18) ^ 9 +
      qPochhammerInfRaw (q ^ 3) (q ^ 3) * qPochhammerInfRaw (q ^ 6) (q ^ 6) ^ 3 *
        qPochhammerInfRaw (q ^ 9) (q ^ 9) ^ 9 -
      qPochhammerInfRaw (q ^ 6) (q ^ 6) ^ 8 * qPochhammerInfRaw (q ^ 9) (q ^ 9) ^ 4 *
        qPochhammerInfRaw (q ^ 18) (q ^ 18) = 0 := by
  have h := eulerFunction_six_cube_nine_six_div_eq q hq
  dsimp only at h
  simp [qPochhammerInf] at h
  have n₃ := diag_ne_zero (norm_pow_lt hq (by decide : (3 : ℕ) ≠ 0))
  have n₉ := diag_ne_zero (norm_pow_lt hq (by decide : (9 : ℕ) ≠ 0))
  have n₁₈ := diag_ne_zero (norm_pow_lt hq (by decide : (18 : ℕ) ≠ 0))
  field_simp at h
  linear_combination h

private lemma psi_neg_sq_identity {q : ℂ} (hq : ‖q‖ < 1) :
    2 * q ^ 3 * qPochhammerInfRaw (q ^ 3) (q ^ 3) * qPochhammerInfRaw (q ^ 6) (q ^ 6) ^ 3 *
        qPochhammerInfRaw (q ^ 9) (q ^ 9) ^ 3 * qPochhammerInfRaw (q ^ 36) (q ^ 36) ^ 6 +
      qPochhammerInfRaw (q ^ 3) (q ^ 3) ^ 2 * qPochhammerInfRaw (q ^ 12) (q ^ 12) ^ 2 *
        qPochhammerInfRaw (q ^ 18) (q ^ 18) ^ 9 -
      qPochhammerInfRaw (q ^ 6) (q ^ 6) ^ 3 * qPochhammerInfRaw (q ^ 9) (q ^ 9) ^ 6 *
        qPochhammerInfRaw (q ^ 12) (q ^ 12) * qPochhammerInfRaw (q ^ 36) (q ^ 36) ^ 3 = 0 := by
  let f (k : ℕ) : ℂ := qPochhammerInfRaw (q ^ k) (q ^ k)
  have h₂ := norm_pow_lt hq two_ne_zero
  have hn (k : ℕ) (hk : k ≠ 0) : f k ≠ 0 := diag_ne_zero (norm_pow_lt hq hk)
  have n₁ := hn 1 (by decide)
  have n₂ := hn 2 (by decide)
  have n₆ := hn 6 (by decide)
  have n₉ := hn 9 (by decide)
  have n₁₈ := hn 18 (by decide)
  have n₃₆ := hn 36 (by decide)
  let X := f 3 * f 12 * f 18 ^ 5 / (f 6 ^ 2 * f 9 ^ 2 * f 36 ^ 2)
  let Y := f 9 * f 36 / f 18
  let A₁ := f 9 ^ 2 / f 18
  let B₁ := f 3 * f 18 ^ 2 / (f 6 * f 9)
  let C₂ := f 12 * f 18 ^ 2 / (f 6 * f 36)
  let D₂ := f 36 ^ 2 / f 18
  have hψn : f 1 * f 4 / f 2 = X - q * Y := by
    have h := ramanujanPsi_neg_dissection q hq
    dsimp only [X, Y]
    rw [show q * (f 9 * f 36 / f 18) = q * f 9 * f 36 / f 18 by ring]
    simpa only [f, pow_one] using h
  have hφ : f 1 ^ 2 / f 2 = A₁ - 2 * q * B₁ := by
    have h := ramanujanPhi_neg_dissection q hq
    dsimp only [A₁, B₁]
    rw [show 2 * q * (f 3 * f 18 ^ 2 / (f 6 * f 9)) =
      2 * q * f 3 * f 18 ^ 2 / (f 6 * f 9) by ring]
    simpa only [f, pow_one] using h
  have hψ₂ : f 4 ^ 2 / f 2 = C₂ + q ^ 2 * D₂ := by
    have h := ramanujanPsi_three_dissection (q ^ 2) h₂
    simp only [← pow_mul] at h
    norm_num at h
    simpa only [f, C₂, D₂, pow_one, mul_div_assoc] using h
  have hsq : (X - q * Y) ^ 2 = (A₁ - 2 * q * B₁) * (C₂ + q ^ 2 * D₂) := by
    rw [← hψn, ← hφ, ← hψ₂]
    field_simp
  have hXY : X * Y = B₁ * C₂ := by
    dsimp only [X, Y, B₁, C₂]
    field_simp
  have hYY : Y ^ 2 = A₁ * D₂ := by
    dsimp only [Y, A₁, D₂]
    field_simp
  have hmain : X ^ 2 - (A₁ * C₂ - 2 * q ^ 3 * B₁ * D₂) = 0 := by
    linear_combination hsq + 2 * q * hXY - q ^ 2 * hYY
  have hmul : (f 6 ^ 4 * f 9 ^ 4 * f 36 ^ 4) *
      (X ^ 2 - (A₁ * C₂ - 2 * q ^ 3 * B₁ * D₂)) =
      f 18 * (2 * q ^ 3 * f 3 * f 6 ^ 3 * f 9 ^ 3 * f 36 ^ 6 +
        f 3 ^ 2 * f 12 ^ 2 * f 18 ^ 9 - f 6 ^ 3 * f 9 ^ 6 * f 12 * f 36 ^ 3) := by
    dsimp only [X, A₁, B₁, C₂, D₂]
    field_simp
    ring
  rw [hmain, mul_zero] at hmul
  exact (mul_eq_zero.mp hmul.symm).resolve_left n₁₈

private lemma euler_three_six_twelve_identity (q : ℂ) (hq : ‖q‖ < 1) :
    eulerFunction (q ^ 3) * eulerFunction (q ^ 6) ^ 4 * eulerFunction (q ^ 12) =
      eulerFunction (q ^ 4) ^ 3 * eulerFunction (q ^ 9) ^ 3 -
        q ^ 3 * eulerFunction q ^ 3 * eulerFunction (q ^ 36) ^ 3 := by
  let f (k : ℕ) : ℂ := qPochhammerInfRaw (q ^ k) (q ^ k)
  have hnorm (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := norm_pow_lt hq hk
  have hn (k : ℕ) (hk : k ≠ 0) : f k ≠ 0 := diag_ne_zero (hnorm k hk)
  have n₁ := hn 1 (by decide)
  have n₂ := hn 2 (by decide)
  have na := hn 3 (by decide)
  have nb := hn 6 (by decide)
  have nc := hn 9 (by decide)
  have nd := hn 12 (by decide)
  have ne := hn 18 (by decide)
  have ng := hn 36 (by decide)
  have h₂ := hnorm 2 (by decide)
  have h₃ := hnorm 3 (by decide)
  have hφ : f 1 ^ 2 / f 2 = f 9 ^ 2 / f 18 - 2 * q * (f 3 * f 18 ^ 2 / (f 6 * f 9)) := by
    rw [show 2 * q * (f 3 * f 18 ^ 2 / (f 6 * f 9)) =
      2 * q * f 3 * f 18 ^ 2 / (f 6 * f 9) by ring]
    simpa only [f, pow_one] using ramanujanPhi_neg_dissection q hq
  have hψ : f 2 ^ 2 / f 1 = f 6 * f 9 ^ 2 / (f 3 * f 18) + q * (f 18 ^ 2 / f 9) := by
    simpa only [f, pow_one, mul_div_assoc] using ramanujanPsi_three_dissection q hq
  have hφ₂ : f 2 ^ 2 / f 4 = f 18 ^ 2 / f 36 - 2 * q ^ 2 * (f 6 * f 36 ^ 2 / (f 12 * f 18)) := by
    have h := ramanujanPhi_neg_dissection (q ^ 2) h₂
    simp only [← pow_mul] at h
    norm_num at h
    rw [show 2 * q ^ 2 * (f 6 * f 36 ^ 2 / (f 12 * f 18)) =
      2 * q ^ 2 * f 6 * f 36 ^ 2 / (f 12 * f 18) by ring]
    simpa only [f, pow_one] using h
  have hψ₂ : f 4 ^ 2 / f 2 = f 12 * f 18 ^ 2 / (f 6 * f 36) + q ^ 2 * (f 36 ^ 2 / f 18) := by
    have h := ramanujanPsi_three_dissection (q ^ 2) h₂
    simp only [← pow_mul] at h
    norm_num at h
    simpa only [f, pow_one, mul_div_assoc] using h
  have h13 : f 1 ^ 3 = (f 6 * f 9 ^ 6 / (f 3 * f 18 ^ 3) +
      4 * q ^ 3 * (f 3 ^ 2 * f 18 ^ 6 / (f 6 ^ 2 * f 9 ^ 3))) - 3 * q * f 9 ^ 3 := by
    have hpow : f 1 ^ 3 = (f 1 ^ 2 / f 2) ^ 2 * (f 2 ^ 2 / f 1) := by field_simp
    rw [hpow, hφ, hψ]
    field_simp
    ring
  have h43 : f 4 ^ 3 = (f 12 ^ 2 * f 18 ^ 6 / (f 6 ^ 2 * f 36 ^ 3) -
      2 * q ^ 6 * (f 6 * f 36 ^ 6 / (f 12 * f 18 ^ 3))) - 3 * q ^ 4 * f 36 ^ 3 := by
    have hpow : f 4 ^ 3 = (f 4 ^ 2 / f 2) ^ 2 * (f 2 ^ 2 / f 4) := by field_simp
    rw [hpow, hψ₂, hφ₂]
    field_simp
    ring
  let x := q ^ 3
  let a := f 3
  let b := f 6
  let c := f 9
  let d := f 12
  let e := f 18
  let g := f 36
  have heq3 : x * a ^ 4 * e ^ 9 + a * b ^ 3 * c ^ 9 - b ^ 8 * c ^ 4 * e = 0 :=
    six_cube_nine_six_cleared hq
  have heq4 : x ^ 2 * b ^ 4 * g ^ 9 + b * d ^ 3 * e ^ 9 - d ^ 8 * e ^ 4 * g = 0 := by
    have h := six_cube_nine_six_cleared h₂
    simp only [← pow_mul] at h
    norm_num at h
    simpa only [x, b, d, e, g, f, show (q ^ 3) ^ 2 = q ^ 6 by ring] using h
  have heq5 : 2 * x * a * b ^ 3 * c ^ 3 * g ^ 6 + a ^ 2 * d ^ 2 * e ^ 9 -
      b ^ 3 * c ^ 6 * d * g ^ 3 = 0 :=
    psi_neg_sq_identity hq
  have hS3 : b ^ 3 * c ^ 6 * g ^ 3 + a ^ 4 * b * c ^ 2 * e ^ 2 * g ^ 3 -
      2 * a ^ 2 * d * e ^ 9 = 0 := by
    have h := two_mul_euler_identity h₃
    simp only [← pow_mul] at h
    norm_num at h
    simpa only [a, b, c, d, e, g, f] using h
  have heq5_new : 4 * x * a * b ^ 2 * c * g ^ 3 + a ^ 4 * d * e ^ 2 - b ^ 2 * c ^ 4 * d = 0 := by
    have h : b * c ^ 2 * g ^ 3 *
        (4 * x * a * b ^ 2 * c * g ^ 3 + a ^ 4 * d * e ^ 2 - b ^ 2 * c ^ 4 * d) = 0 := by
      linear_combination 2 * heq5 + d * hS3
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (mul_ne_zero nb (pow_ne_zero 2 nc)) (pow_ne_zero 3 ng))
  let T4 := -b ^ 5 * c ^ 13 * d * g ^ 3 - 8 * a ^ 2 * b * c ^ 7 * d ^ 7 * e ^ 4 * g +
    11 * a ^ 2 * b ^ 2 * c ^ 7 * d ^ 2 * e ^ 9 - 3 * a ^ 4 * b ^ 3 * c ^ 9 * d * e ^ 2 * g ^ 3 +
    a ^ 6 * c ^ 3 * d ^ 2 * e ^ 11
  have hT4 : T4 = 0 := by
    have heq45 : 16 * a ^ 2 * c ^ 2 *
        (x ^ 2 * b ^ 4 * g ^ 9 + b * d ^ 3 * e ^ 9 - d ^ 8 * e ^ 4 * g) -
        (4 * x * a * b ^ 2 * c * g ^ 3 - (a ^ 4 * d * e ^ 2 - b ^ 2 * c ^ 4 * d)) *
          g ^ 3 * (4 * x * a * b ^ 2 * c * g ^ 3 + a ^ 4 * d * e ^ 2 - b ^ 2 * c ^ 4 * d) =
        0 := by
      rw [heq4, heq5_new]
      ring
    have hmul : 2 * d * T4 = 0 := by
      dsimp only [T4]
      linear_combination b * c ^ 5 * heq45 -
        c ^ 3 * d ^ 2 * (3 * b ^ 2 * c ^ 4 + a ^ 4 * e ^ 2) * hS3
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero nd)
  let T1 := -x * b ^ 5 * c ^ 10 * g ^ 6 - 2 * a * b * c ^ 7 * d ^ 7 * e ^ 4 * g +
    3 * a * b ^ 2 * c ^ 7 * d ^ 2 * e ^ 9 - x * a ^ 2 * b ^ 2 * c ^ 4 * d * e ^ 9 * g ^ 3 -
    a ^ 2 * b ^ 8 * c ^ 4 * d * e ^ 3 * g ^ 3 + x * a ^ 6 * d * e ^ 11 * g ^ 3
  have hT1 : T1 = 0 := by
    have hmul : 4 * a * T1 = 0 := by
      dsimp only [T1]
      linear_combination hT4 + 4 * a ^ 3 * d * e ^ 2 * g ^ 3 * heq3 -
        (b ^ 3 * c ^ 9 * g ^ 3 + a ^ 2 * c ^ 3 * d * e ^ 9) * heq5_new
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) na)
  let T := a * c ^ 6 * d ^ 3 * e ^ 9 - 2 * x ^ 2 * a * b ^ 3 * c ^ 6 * g ^ 9 -
    x * b ^ 3 * c ^ 9 * d * g ^ 6 - 4 * x ^ 2 * a ^ 3 * d * e ^ 9 * g ^ 6 -
    a ^ 2 * b ^ 6 * c ^ 3 * d ^ 2 * e ^ 3 * g ^ 3
  have hT : T = 0 := by
    have hmul : b ^ 2 * c * T = 0 := by
      dsimp only [T]
      linear_combination d * hT1 - 2 * a * b * c ^ 7 * heq4 -
        x * a ^ 2 * d * e ^ 9 * g ^ 3 * heq5_new
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 nb) nc)
  have hdiff : a * b ^ 2 * c ^ 3 * d * e ^ 3 * g ^ 3 *
      (f 4 ^ 3 * f 9 ^ 3 - q ^ 3 * f 1 ^ 3 * f 36 ^ 3 - f 3 * f 6 ^ 4 * f 12) = T := by
    rw [h43, h13]
    dsimp only [T, x, a, b, c, d, e, g]
    field_simp
    ring
  rw [hT] at hdiff
  have hzero : f 4 ^ 3 * f 9 ^ 3 - q ^ 3 * f 1 ^ 3 * f 36 ^ 3 - f 3 * f 6 ^ 4 * f 12 = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero na (pow_ne_zero 2 nb)) (pow_ne_zero 3 nc)) nd) (pow_ne_zero 3 ne))
      (pow_ne_zero 3 ng))
  have hf : ∀ k : ℕ, k ≠ 0 → eulerFunction (q ^ k) = f k := fun k hk =>
    (qPochhammerInfRaw_eq_eulerFunction (hnorm k hk)).symm
  rw [hf 3 (by decide), hf 6 (by decide), hf 12 (by decide), hf 4 (by decide),
    hf 9 (by decide), show eulerFunction q = f 1 by simpa [pow_one] using hf 1 one_ne_zero,
    hf 36 (by decide)]
  linear_combination -hzero

private lemma euler_neg_diag {r : ℂ} (hr : ‖r‖ < 1) :
    eulerFunction (-r) =
      eulerFunction (r ^ 2) ^ 3 / (eulerFunction r * eulerFunction (r ^ 4)) := by
  have hneg : ‖-r‖ < 1 := by simpa only [norm_neg] using hr
  have h₂ := norm_pow_lt hr two_ne_zero
  have h₄ := norm_pow_lt hr (by decide : (4 : ℕ) ≠ 0)
  have hsplit := qPochhammerInfRaw_split (-r) (-r) hneg 2
  rw [Fin.prod_univ_two] at hsplit
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, ← sq, neg_sq] at hsplit
  rw [← qPochhammerInfRaw_eq_eulerFunction hneg, hsplit,
    (ramanujan_psi_f_chi_eq_qPochhammer r hr).2.2.1, div_mul_eq_mul_div, ← pow_succ,
    qPochhammerInfRaw_eq_eulerFunction hr, qPochhammerInfRaw_eq_eulerFunction h₂,
    qPochhammerInfRaw_eq_eulerFunction h₄]

private lemma euler_six_pow_seven {q : ℂ} (hq : ‖q‖ < 1) :
    eulerFunction (q ^ 6) ^ 7 =
      eulerFunction (q ^ 3) *
        (eulerFunction (q ^ 4) ^ 3 * eulerFunction (-q ^ 9) ^ 3 +
          q ^ 3 * eulerFunction (-q) ^ 3 * eulerFunction (q ^ 36) ^ 3) := by
  have hneg := euler_three_six_twelve_identity (-q) (by simpa only [norm_neg] using hq)
  simp only [(by decide : Even (4 : ℕ)).neg_pow, (by decide : Even (6 : ℕ)).neg_pow,
    (by decide : Even (12 : ℕ)).neg_pow, (by decide : Even (36 : ℕ)).neg_pow,
    (by decide : Odd (3 : ℕ)).neg_pow, (by decide : Odd (9 : ℕ)).neg_pow] at hneg
  have h₃ := norm_pow_lt hq (by decide : (3 : ℕ) ≠ 0)
  have h₁₂ := norm_pow_lt hq (by decide : (12 : ℕ) ≠ 0)
  have hed := euler_neg_diag h₃
  simp only [← pow_mul] at hed
  norm_num at hed
  rw [hed] at hneg
  have n₃ := euler_ne_zero h₃
  have n₁₂ := euler_ne_zero h₁₂
  field_simp at hneg ⊢
  linear_combination hneg

section Transfer

open UpperHalfPlane Function

local notation "𝕢" => Periodic.qParam 1

private def Represents (F : ℤ⟦X⟧) (f : ℂ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (F.coeff n : ℂ) * 𝕢 τ ^ n) (f (𝕢 τ))

private lemma Represents.add {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g) :
    Represents (F + G) (fun q ↦ f q + g q) := by
  intro τ
  simpa only [map_add, Int.cast_add, add_mul] using (hf τ).add (hg τ)

private lemma Represents.mul {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g) :
    Represents (F * G) (fun q ↦ f q * g q) := by
  intro τ
  let ι := Int.castRingHom ℂ
  simpa [← map_mul, coeff_map, ι] using
    ModularCurve.hasSum_qParam_mul 1 one_pos (map ι F) (map ι G)
      (fun z ↦ f (𝕢 z)) (fun z ↦ g (𝕢 z))
      (by simpa [coeff_map, ι, Represents] using hf)
      (by simpa [coeff_map, ι, Represents] using hg) τ

private lemma Represents.pow {F : ℤ⟦X⟧} {f : ℂ → ℂ} (hf : Represents F f) :
    ∀ k : ℕ, Represents (F ^ k) (fun q ↦ f q ^ k)
  | 0 => by
      intro τ
      simpa +contextual [coeff_one, apply_ite, ite_mul] using hasSum_ite_eq (0 : ℕ) (1 : ℂ)
  | k + 1 => by
      simpa [pow_succ] using (Represents.pow hf k).mul hf

private lemma Represents.neg_arg {F : ℤ⟦X⟧} {f : ℂ → ℂ} (hf : Represents F f) :
    Represents (rescale (-1 : ℤ) F) (fun q ↦ f (-q)) := by
  intro τ
  let τ' : ℍ := ⟨(τ : ℂ) + 1 / 2, by simp [τ.im_pos]⟩
  have hcoe : (τ' : ℂ) = (τ : ℂ) + 1 / 2 := rfl
  have hq : 𝕢 τ' = -𝕢 τ := by
    rw [Periodic.qParam, Periodic.qParam, hcoe, Complex.ofReal_one, div_one, div_one,
      show 2 * (Real.pi : ℂ) * Complex.I * ((τ : ℂ) + 1 / 2) =
        2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) + (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have h' := hf τ'
  rw [hq] at h'
  refine h'.congr_fun fun n ↦ ?_
  rw [coeff_rescale, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    mul_assoc, mul_left_comm ((-1 : ℂ) ^ n), ← mul_pow, neg_one_mul]

private lemma Represents.eq_of_eval {F G : ℤ⟦X⟧} {f g : ℂ → ℂ}
    (hf : Represents F f) (hg : Represents G g)
    (heq : ∀ q : ℂ, ‖q‖ < 1 → f q = g q) : F = G := by
  have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [cuspFunction, Pi.zero_comp, Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := hzero ▸ analyticAt_const
  let c (m : ℕ) : ℂ := (F.coeff m : ℂ) - G.coeff m
  have hh := hasFPowerSeriesOnBall_cuspFunction (c := c) one_pos han (fun τ ↦ by
    have he := heq _ (Periodic.norm_qParam_lt_one one_pos τ.im_pos)
    simpa [c, smul_eq_mul, sub_mul, he] using (hf τ).sub (hg τ))
  rw [hzero] at hh
  have hz := hh.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.EventuallyEq.refl _ _)
  apply PowerSeries.ext
  intro n
  have hc := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := c) n).mp
    (congrFun hz n)
  simpa [c, sub_eq_zero] using hc

private lemma represents_euler (k : ℕ) (hk : k ≠ 0) :
    Represents (𝔣 k) (fun q ↦ eulerFunction (q ^ k)) := by
  rw [qEulerProduct_eq_expand k hk]
  intro τ
  have hq : ‖𝕢 τ ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (Periodic.norm_qParam_lt_one one_pos τ.im_pos) hk
  have hinj : Function.Injective (k * ·) := mul_right_injective₀ hk
  apply (hinj.hasSum_iff ?_).mp
  · refine (hasSum_eulerFunction_pentagonalSeries hq).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
    congr 1
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨m, rfl⟩ := hn
      simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    · simp [coeff_pentagonalSeries_eq_zero _ hn]
  · intro n hn
    have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
    simp [coeff_expand_of_not_dvd _ _ _ hd]

private lemma represents_X : Represents (X : ℤ⟦X⟧) id := by
  intro τ
  simpa +contextual [coeff_X, apply_ite, ite_mul] using hasSum_ite_eq (1 : ℕ) (𝕢 τ)

/-- For the integral Euler products `f k = ∏ m ≥ 1, (1 - X ^ (k*m))`, the product
`f 4 ^ 3 * f 9 ^ 3` splits as `f 3 * f 6 ^ 4 * f 12 + X ^ 3 * f 1 ^ 3 * f 36 ^ 3`. -/
public lemma qEulerProduct_three_six_twelve :
    𝔣 4 ^ 3 * 𝔣 9 ^ 3 = 𝔣 3 * 𝔣 6 ^ 4 * 𝔣 12 + X ^ 3 * 𝔣 1 ^ 3 * 𝔣 36 ^ 3 := by
  have h1 := represents_euler 1 one_ne_zero
  simp only [pow_one] at h1
  have h3 := represents_euler 3 (by decide)
  have h4 := represents_euler 4 (by decide)
  have h6 := represents_euler 6 (by decide)
  have h9 := represents_euler 9 (by decide)
  have h12 := represents_euler 12 (by decide)
  have h36 := represents_euler 36 (by decide)
  have lhs := (h4.pow 3).mul (h9.pow 3)
  have rhs := ((h3.mul (h6.pow 4)).mul h12).add
    (((represents_X.pow 3).mul (h1.pow 3)).mul (h36.pow 3))
  exact lhs.eq_of_eval rhs fun q hq ↦ (eq_sub_iff_add_eq.mp
    (euler_three_six_twelve_identity q hq)).symm

private lemma euler_six_pow_seven_series :
    𝔣 6 ^ 7 =
      𝔣 3 * (𝔣 4 ^ 3 * rescale (-1 : ℤ) (𝔣 9) ^ 3 +
        X ^ 3 * rescale (-1 : ℤ) (𝔣 1) ^ 3 * 𝔣 36 ^ 3) := by
  have h1 := represents_euler 1 one_ne_zero
  simp only [pow_one] at h1
  have h3 := represents_euler 3 (by decide)
  have h4 := represents_euler 4 (by decide)
  have h6 := represents_euler 6 (by decide)
  have h9 := represents_euler 9 (by decide)
  have h36 := represents_euler 36 (by decide)
  have hn1 : Represents (rescale (-1 : ℤ) (𝔣 1)) (fun q ↦ eulerFunction (-q)) :=
    h1.neg_arg
  have hn9 : Represents (rescale (-1 : ℤ) (𝔣 9)) (fun q ↦ eulerFunction (-q ^ 9)) := by
    simpa only [(by decide : Odd (9 : ℕ)).neg_pow] using h9.neg_arg
  have lhs := h6.pow 7
  have rhs := h3.mul (Represents.add ((h4.pow 3).mul (hn9.pow 3))
    (((represents_X.pow 3).mul (hn1.pow 3)).mul (h36.pow 3)))
  exact lhs.eq_of_eval rhs fun _ hq ↦ euler_six_pow_seven hq

end Transfer

/-- The numerator $f_2^7 / f_1$ in $\mathbb{Z}[[X]]$ after reducing $a_{p-6}$ modulo $p$. -/
private noncomputable def numSeries : ℤ⟦X⟧ :=
  𝔣 2 ^ 7 * invOfUnit (𝔣 1) 1

private lemma euler_one_mul_numSeries : 𝔣 1 * numSeries = 𝔣 2 ^ 7 := by
  have hc : constantCoeff (𝔣 1) = ((1 : ℤˣ) : ℤ) := by
    simpa using constantCoeff_qEulerProduct (k := 1) le_rfl
  rw [numSeries, mul_left_comm, mul_invOfUnit _ _ hc, mul_one]

private lemma expand_three_numSeries :
    expand 3 (by decide) numSeries =
      𝔣 4 ^ 3 * rescale (-1 : ℤ) (𝔣 9 ^ 3) +
        X ^ 3 * (rescale (-1 : ℤ) (𝔣 1 ^ 3) * 𝔣 36 ^ 3) := by
  have hexp : 𝔣 3 * expand 3 (by decide) numSeries = 𝔣 6 ^ 7 := by
    have h := congrArg (expand 3 (by decide)) euler_one_mul_numSeries
    rw [map_mul, map_pow, expand_qEulerProduct 3 1 (by decide) one_ne_zero,
      expand_qEulerProduct 3 2 (by decide) two_ne_zero,
      show 3 * 1 = 3 by decide, show 3 * 2 = 6 by decide] at h
    exact h
  have hf3 : 𝔣 3 ≠ 0 := by
    intro h0
    have hc := constantCoeff_qEulerProduct (k := 3) (by decide)
    rw [h0, map_zero] at hc
    exact one_ne_zero hc.symm
  have hid := hexp.trans euler_six_pow_seven_series
  have hcancel := mul_left_cancel₀ hf3 hid
  simpa only [map_pow, mul_assoc] using hcancel

private lemma euler_cube_eq_expand (k : ℕ) (hk : k ≠ 0) :
    𝔣 k ^ 3 = expand k hk jacobiCubeSeries := by
  have hexp : 𝔣 k = expand k hk (𝔣 1) := by
    simpa only [Nat.mul_one] using (expand_qEulerProduct k 1 hk one_ne_zero).symm
  rw [hexp, ← map_pow, qEulerProduct_one, pentagonalSeries_pow_three]

private lemma right_eq_zero_of_sq_add_sq {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 3 ∨ p % 8 = 7) {a b : ZMod p} (h : a ^ 2 + b ^ 2 = 0) : b = 0 := by
  have hp4 : p % 4 = 3 := by omega
  have ha : a = 0 := by
    by_contra ha0
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq ha0 (eq_neg_of_add_eq_zero_left h) hp4
  rw [ha, zero_pow two_ne_zero, zero_add] at h
  exact eq_zero_of_pow_eq_zero h

private lemma left_eq_zero_of_sq_add_sq {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 3 ∨ p % 8 = 7) {a b : ZMod p} (h : a ^ 2 + b ^ 2 = 0) : a = 0 :=
  right_eq_zero_of_sq_add_sq hp8 (by rw [add_comm]; exact h)

private lemma coeff_numSeries_cast_eq_zero {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 3 ∨ p % 8 = 7) {m : ℕ} (hm : p ∣ 24 * m + 13) :
    ((coeff m numSeries : ℤ) : ZMod p) = 0 := by
  classical
  have h3m : coeff m numSeries = coeff (3 * m) (expand 3 (by decide) numSeries) :=
    (coeff_expand_mul 3 (by decide) numSeries m).symm
  rw [h3m, expand_three_numSeries, map_add, Int.cast_add]
  have hpart1 : ((coeff (3 * m) (𝔣 4 ^ 3 * rescale (-1 : ℤ) (𝔣 9 ^ 3)) : ℤ) : ZMod p) = 0 := by
    rw [euler_cube_eq_expand 4 (by decide), euler_cube_eq_expand 9 (by decide),
      coeff_mul, Int.cast_sum]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    have hab : a + b = 3 * m := Finset.mem_antidiagonal.mp hab
    rw [Int.cast_mul, coeff_expand, coeff_rescale, coeff_expand]
    split_ifs with ha hb
    · by_cases hu : ∃ u : ℕ, (u + 1).choose 2 = a / 4
      · obtain ⟨u, hu⟩ := hu
        by_cases hv : ∃ v : ℕ, (v + 1).choose 2 = b / 9
        · obtain ⟨v, hv⟩ := hv
          have ha' : a = 4 * (u + 1).choose 2 := by rw [hu, Nat.mul_div_cancel' ha]
          have hb' : b = 9 * (v + 1).choose 2 := by rw [hv, Nat.mul_div_cancel' hb]
          have hsq : 24 * m + 13 = (4 * u + 2) ^ 2 + (6 * v + 3) ^ 2 := by
            have h2u := two_mul_choose_two_succ u
            have h2v := two_mul_choose_two_succ v
            nlinarith only [hab, ha', hb', h2u, h2v]
          have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hm
          rw [hsq] at hz
          push_cast at hz
          have hv₀ := right_eq_zero_of_sq_add_sq hp8 hz
          have hp3 : (3 : ZMod p) ≠ 0 := by
            intro h3
            have h3d : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
            have hle : p ≤ 3 := Nat.le_of_dvd (by decide) h3d
            have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
            rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl
            · exact absurd h3d (by decide)
            · rw [Nat.dvd_iff_mod_eq_zero] at hm
              omega
          have hv₀' : 2 * (v : ZMod p) + 1 = 0 := by
            have hmul : (3 : ZMod p) * (2 * (v : ZMod p) + 1) = 0 := by linear_combination hv₀
            exact (mul_eq_zero.mp hmul).resolve_left hp3
          rw [← hv, coeff_jacobiCubeSeries_triangle]
          push_cast
          rw [hv₀', mul_zero, mul_zero, mul_zero]
        · rw [coeff_jacobiCubeSeries_eq_zero (not_exists.mp hv), mul_zero, Int.cast_zero,
            mul_zero]
      · rw [coeff_jacobiCubeSeries_eq_zero (not_exists.mp hu), Int.cast_zero, zero_mul]
    · simp
    · simp
    · simp
  have hpart2 : ((coeff (3 * m) (X ^ 3 * (rescale (-1 : ℤ) (𝔣 1 ^ 3) * 𝔣 36 ^ 3)) : ℤ) :
      ZMod p) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with hm3
    · rw [euler_cube_eq_expand 1 one_ne_zero, expand_one_apply,
        euler_cube_eq_expand 36 (by decide), coeff_mul, Int.cast_sum]
      refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
      have hab : a + b = 3 * m - 3 := Finset.mem_antidiagonal.mp hab
      rw [Int.cast_mul, coeff_rescale, coeff_expand]
      split_ifs with hb
      · by_cases hu : ∃ u : ℕ, (u + 1).choose 2 = a
        · obtain ⟨u, hu⟩ := hu
          by_cases hv : ∃ v : ℕ, (v + 1).choose 2 = b / 36
          · obtain ⟨v, hv⟩ := hv
            have hb' : b = 36 * (v + 1).choose 2 := by rw [hv, Nat.mul_div_cancel' hb]
            have hsq : 24 * m + 13 = (2 * u + 1) ^ 2 + (12 * v + 6) ^ 2 := by
              have hab' : a + b + 3 = 3 * m := by omega
              have h2u := two_mul_choose_two_succ u
              have h2v := two_mul_choose_two_succ v
              nlinarith only [hab', hu, hb', h2u, h2v]
            have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hm
            rw [hsq] at hz
            push_cast at hz
            have hu₀ := left_eq_zero_of_sq_add_sq hp8 hz
            rw [← hu, coeff_jacobiCubeSeries_triangle]
            push_cast
            rw [hu₀, mul_zero, mul_zero, zero_mul]
          · rw [coeff_jacobiCubeSeries_eq_zero (not_exists.mp hv), Int.cast_zero, mul_zero]
        · rw [coeff_jacobiCubeSeries_eq_zero (not_exists.mp hu), mul_zero, Int.cast_zero,
            zero_mul]
      · simp
    · simp
  rw [hpart1, hpart2, add_zero]

private lemma euler_pow_reduction {p : ℕ} (hp : p.Prime) :
    map (Int.castRingHom (ZMod p)) (𝔣 2 ^ p) = map (Int.castRingHom (ZMod p)) (𝔣 (2 * p)) := by
  ext j
  rw [coeff_map, coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff]
  simpa using qEulerProduct_iterated_primePower_congruence p 1 2 1 1 hp (by decide)
    (by decide) (by decide) (by decide) j

private noncomputable def expandedInverse (k : ℕ) (hk : k ≠ 0) : ℤ⟦X⟧ :=
  expand k hk (invOfUnit (𝔣 1) 1)

private lemma euler_mul_expandedInverse (k : ℕ) (hk : k ≠ 0) :
    𝔣 k * expandedInverse k hk = 1 := by
  rw [qEulerProduct_eq_expand k hk, expandedInverse, ← map_mul, ← qEulerProduct_one,
    mul_invOfUnit, map_one]
  simpa using constantCoeff_qEulerProduct (k := 1) le_rfl

private lemma series_reduction {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    map (Int.castRingHom (ZMod p)) (generalizedCubicPartitionSeries (p - 6)) =
      map (Int.castRingHom (ZMod p)) (numSeries * expandedInverse (2 * p)
        (Nat.mul_ne_zero two_ne_zero hp.ne_zero)) := by
  let ι := Int.castRingHom (ZMod p)
  let A := 𝔣 1 * 𝔣 2 ^ (p - 6 - 1)
  let S := generalizedCubicPartitionSeries (p - 6)
  let I := expandedInverse (2 * p) (Nat.mul_ne_zero two_ne_zero hp.ne_zero)
  have hAS : S * A = 1 := by
    rw [mul_comm, show S = invOfUnit A 1 by rfl, mul_invOfUnit]
    simp [A, constantCoeff_qEulerProduct le_rfl, constantCoeff_qEulerProduct (by decide : 1 ≤ 2)]
  have hAN : A * numSeries = 𝔣 2 ^ p := by
    calc A * numSeries = (𝔣 1 * numSeries) * 𝔣 2 ^ (p - 6 - 1) := by dsimp [A]; ring
      _ = 𝔣 2 ^ p := by
          rw [euler_one_mul_numSeries, ← pow_add, show 7 + (p - 6 - 1) = p by omega]
  change map ι S = map ι (numSeries * I)
  calc map ι S = map ι (S * (𝔣 (2 * p) * I)) := by
        rw [euler_mul_expandedInverse, mul_one]
    _ = map ι (S * (A * numSeries) * I) := by
        simp only [map_mul, hAN, euler_pow_reduction hp, mul_assoc, ι]
    _ = map ι (numSeries * I) := by rw [← mul_assoc S A, hAS, one_mul]

private lemma coeff_mul_expandedInverse_cast_eq_zero {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 3 ∨ p % 8 = 7) {m : ℕ} (hm : p ∣ 24 * m + 13) (hk : 2 * p ≠ 0) :
    ((coeff m (numSeries * expandedInverse (2 * p) hk) : ℤ) : ZMod p) = 0 := by
  rw [coeff_mul, Int.cast_sum]
  refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
  have hij : i + j = m := Finset.mem_antidiagonal.mp hij
  rw [Int.cast_mul, expandedInverse]
  by_cases hd : 2 * p ∣ j
  · have hpj : p ∣ j := (dvd_mul_left p 2).trans hd
    have hsplit : 24 * m + 13 = (24 * i + 13) + 24 * j := by rw [← hij]; ring
    rw [hsplit] at hm
    have hi : p ∣ 24 * i + 13 := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpj 24)).mpr hm
    rw [coeff_numSeries_cast_eq_zero hp8 hi, zero_mul]
  · rw [coeff_expand_of_not_dvd _ _ _ hd, Int.cast_zero, mul_zero]

private lemma congruence_of_dvd {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hp8 : p % 8 = 3 ∨ p % 8 = 7) {m : ℕ} (hm : p ∣ 24 * m + 13) :
    (p : ℤ) ∣ generalizedCubicPartitionCount (p - 6) m := by
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have h := congrArg (coeff m) (series_reduction hp hp7)
  simp only [coeff_map, Int.coe_castRingHom] at h
  rw [generalizedCubicPartitionCount, h]
  exact coeff_mul_expandedInverse_cast_eq_zero hp8 hm _

end generalizedCubicPartitionCongruences

@[expose] public section

open generalizedCubicPartitionCongruences in
/-- **Amdeberhan–Sellers–Singh congruences.** For every natural number $n$, the generalized
cubic partition numbers satisfy $a_3(7n + 4) \equiv 0 \pmod{7}$ and
$a_5(11n + 10) \equiv 0 \pmod{11}$.

Source: Russelle Guadalupe, *A Note on Congruences for Generalized Cubic Partitions Modulo
Primes*, INTEGERS 25 (2025), Article A20, Theorem 1 (quoting Amdeberhan, Sellers, and
Singh), Equations (1) and (2). -/
public theorem generalizedCubicPartitionCount_seven_eleven (n : ℕ) :
    (7 : ℤ) ∣ generalizedCubicPartitionCount 3 (7 * n + 4) ∧
      (11 : ℤ) ∣ generalizedCubicPartitionCount 5 (11 * n + 10) := by
  refine ⟨?_, ?_⟩
  · exact generalizedCubicPartitionCount_prime_five_seven_mod_eight
      Nat.prime_seven (Or.inr rfl) (by decide : 7 ∣ 8 * 4 + 3) n
  · have h11 : Nat.Prime 11 := by decide
    have hdvd : 11 ∣ 24 * (11 * n + 10) + 13 := ⟨24 * n + 23, by ring⟩
    exact congruence_of_dvd h11 (by decide) (Or.inl rfl) hdvd

open generalizedCubicPartitionCongruences in
/-- **Generalized cubic partition congruences modulo primes $p \ge 7$, $p \equiv 3, 7 \pmod 8$.**
Let $a_c(n)$ be the generalized cubic partition numbers and let $p \ge 7$ be a prime with
$p \equiv 3$ or $p \equiv 7 \pmod 8$. Then
$a_{p-6}\bigl(pn + 13(p^2 - 1)/24\bigr) \equiv 0 \pmod p$ for every natural number $n$.

Since $24 \mid p^2 - 1$, the shift $13(p^2 - 1)/24$ is a natural number.

Source: Russelle Guadalupe, *A Note on Congruences for Generalized Cubic Partitions Modulo
Primes*, INTEGERS 25 (2025), Article A20, Theorem 3, Equation (13). -/
public theorem generalizedCubicPartitionCount_prime_three_seven_mod_eight {p : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hp8 : p % 8 = 3 ∨ p % 8 = 7) (n : ℕ) :
    (p : ℤ) ∣ generalizedCubicPartitionCount (p - 6) (p * n + 13 * (p ^ 2 - 1) / 24) := by
  have h24 : 24 ∣ p ^ 2 - 1 := by
    have hp1 : 1 ≤ p := by omega
    have hsq : (p - 1) * (p + 1) = p ^ 2 - 1 := by
      zify [hp1, show 1 ≤ p ^ 2 by nlinarith]
      ring
    rw [← hsq]
    have h8 : 8 ∣ (p - 1) * (p + 1) := by
      rcases hp8 with h | h
      · have h2 : 2 ∣ p - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
        have h4 : 4 ∣ p + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
        simpa [show 2 * 4 = 8 by decide] using mul_dvd_mul h2 h4
      · have h8' : 8 ∣ p + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
        exact dvd_mul_of_dvd_right h8' (p - 1)
    have h3 : 3 ∣ (p - 1) * (p + 1) := by
      have hp3 : p % 3 ≠ 0 := by
        intro h0
        rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_iff_mod_eq_zero.mpr h0) with h | h <;> omega
      rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
      · exact dvd_mul_of_dvd_left (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (p + 1)
      · exact dvd_mul_of_dvd_right (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (p - 1)
    exact (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd h8 h3
  have hdvd : p ∣ 24 * (p * n + 13 * (p ^ 2 - 1) / 24) + 13 := by
    have h24' : 24 ∣ 13 * (p ^ 2 - 1) := dvd_mul_of_dvd_right h24 13
    have hp1 : 1 ≤ p ^ 2 := by nlinarith
    refine ⟨24 * n + 13 * p, ?_⟩
    calc 24 * (p * n + 13 * (p ^ 2 - 1) / 24) + 13
        = 24 * (p * n) + 24 * (13 * (p ^ 2 - 1) / 24) + 13 := by ring
      _ = 24 * (p * n) + 13 * (p ^ 2 - 1) + 13 := by rw [Nat.mul_div_cancel' h24']
      _ = p * (24 * n + 13 * p) := by
          zify [hp1]
          ring
  exact congruence_of_dvd hp hp7 hp8 hdvd

end

end MetaMathlibExt
