/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProduct

/-!
# The 2-dissection of `f₉ / f₁`

Ramanujan's theta product identity at a primitive cube root of unity gives the even and odd
Euler-product quotients. The identity on the punctured unit disk transfers to integer power series
with the denominators cleared.

Statements from Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of
Kathiravan, Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of
Integer Sequences 28 (2025), Article 25.6.1, Lemma 7.
-/

open PowerSeries

namespace MetaMathlibExt

namespace f9_div_f1_two_dissection

open QPochhammer
open one_div_f1_pow_four_eight_twelve_two_dissection (euler_ne)

local notation "P" => qPochhammerInfRaw
local notation "E" => eulerFunction

private lemma norm_pow_lt {q : ℂ} (h : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) h hn

private lemma pair_prod (a q : ℂ) (h : ‖q‖ < 1) :
    P a q * P (-a) q = P (a ^ 2) (q ^ 2) := by
  have hp := (hasProd_qPochhammerInf a q h).mul (hasProd_qPochhammerInf (-a) q h)
  apply hp.unique
  exact (hasProd_qPochhammerInf (a ^ 2) (q ^ 2) (norm_pow_lt h two_ne_zero)).congr_fun
    fun n => by ring

private lemma cube_prod (ω a q : ℂ) (hω : IsPrimitiveRoot ω 3) (h : ‖q‖ < 1) :
    P (ω * a) q * P (ω ^ 2 * a) q * P a q = P (a ^ 3) (q ^ 3) := by
  have hs : 1 + ω + ω ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using hω.geom_sum_eq_zero (by decide)
  have hp := ((hasProd_qPochhammerInf (ω * a) q h).mul
    (hasProd_qPochhammerInf (ω ^ 2 * a) q h)).mul (hasProd_qPochhammerInf a q h)
  apply hp.unique
  apply (hasProd_qPochhammerInf (a ^ 3) (q ^ 3) (norm_pow_lt h (by decide))).congr_fun
  intro n
  linear_combination ((a * q ^ n) ^ 2 - (a * q ^ n) ^ 3) * (hω.pow_eq_one) +
    ((a * q ^ n) ^ 2 - a * q ^ n) * hs

private lemma residue_pair {q : ℂ} (h : ‖q‖ < 1) :
    P q (q ^ 6) * P (q ^ 5) (q ^ 6) = E q * E (q ^ 6) / (E (q ^ 2) * E (q ^ 3)) := by
  have h2 := norm_pow_lt h two_ne_zero
  have h3 := norm_pow_lt h (by decide : (3 : ℕ) ≠ 0)
  have h6 := norm_pow_lt h (by decide : (6 : ℕ) ≠ 0)
  have he := qPochhammerInfRaw_split q q h 2
  have ho := qPochhammerInfRaw_split q (q ^ 2) h2 3
  have ht := qPochhammerInfRaw_split (q ^ 3) (q ^ 3) h3 2
  norm_num [Fin.prod_univ_two, Fin.prod_univ_three, ← pow_add, ← pow_mul, ← pow_succ'] at he ho ht
  rw [qPochhammerInfRaw_eq_eulerFunction h,
    qPochhammerInfRaw_eq_eulerFunction h2] at he
  rw [qPochhammerInfRaw_eq_eulerFunction h3,
    qPochhammerInfRaw_eq_eulerFunction h6] at ht
  apply (eq_div_iff (mul_ne_zero (euler_ne h2) (euler_ne h3))).mpr
  rw [he, ho, ht]
  ring

private lemma thirds_pair {q : ℂ} (h : ‖q‖ < 1) :
    P q (q ^ 3) * P (q ^ 2) (q ^ 3) = E q / E (q ^ 3) := by
  have ht := qPochhammerInfRaw_split q q h 3
  norm_num [Fin.prod_univ_three, ← pow_succ'] at ht
  rw [qPochhammerInfRaw_eq_eulerFunction h,
    qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt h (by decide))] at ht
  exact (eq_div_iff (euler_ne (norm_pow_lt h (by decide)))).mpr ht.symm

private lemma odd_pair {q : ℂ} (h : ‖q‖ < 1) :
    P q (q ^ 2) = E q / E (q ^ 2) := by
  have ht := qPochhammerInfRaw_split q q h 2
  norm_num [Fin.prod_univ_two, ← pow_succ'] at ht
  rw [qPochhammerInfRaw_eq_eulerFunction h,
    qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt h two_ne_zero)] at ht
  exact (eq_div_iff (euler_ne (norm_pow_lt h two_ne_zero))).mpr ht.symm

private lemma theta_positive {q : ℂ} (h : ‖q‖ < 1) :
    ramanujanThetaRaw q (q ^ 5) =
      E (q ^ 2) ^ 2 * E (q ^ 3) * E (q ^ 12) / (E q * E (q ^ 4) * E (q ^ 6)) := by
  have h6 := norm_pow_lt h (by decide : (6 : ℕ) ≠ 0)
  have hr := residue_pair h
  have hr2 := residue_pair (norm_pow_lt h two_ne_zero)
  norm_num [← pow_mul] at hr2
  have hp : (P (-q) (q ^ 6) * P (-(q ^ 5)) (q ^ 6)) *
      (P q (q ^ 6) * P (q ^ 5) (q ^ 6)) = P (q ^ 2) (q ^ 12) * P (q ^ 10) (q ^ 12) := by
    calc
      _ = (P q (q ^ 6) * P (-q) (q ^ 6)) *
          (P (q ^ 5) (q ^ 6) * P (-(q ^ 5)) (q ^ 6)) := by ring
      _ = _ := by rw [pair_prod q _ h6, pair_prod (q ^ 5) _ h6]; simp only [← pow_mul]
  have hrne : P q (q ^ 6) * P (q ^ 5) (q ^ 6) ≠ 0 := by
    rw [hr]
    exact div_ne_zero (mul_ne_zero (euler_ne h) (euler_ne h6))
      (mul_ne_zero (euler_ne (norm_pow_lt h two_ne_zero))
        (euler_ne (norm_pow_lt h (by decide))))
  have ht := ramanujanThetaRaw_eq_qPochhammerInfRaw (a := q) (b := q ^ 5)
    (by simpa only [← pow_succ'] using h6)
  simp only [← pow_succ', qPochhammerInfRaw_eq_eulerFunction h6] at ht
  norm_num at ht
  rw [ht, mul_assoc, (eq_div_iff hrne).mpr hp, hr2, hr]
  field_simp

private lemma theta_cube_root {q ω : ℂ} (h : ‖q‖ < 1) (hω : IsPrimitiveRoot ω 3) :
    ramanujanThetaRaw (-ω * q) (-(ω ^ 2) * q) =
      E (q ^ 2) ^ 2 * E (q ^ 3) / (E q * E (q ^ 6)) := by
  have hb : (-ω * q) * (-(ω ^ 2) * q) = q ^ 2 := by
    linear_combination q ^ 2 * hω.pow_eq_one
  have h2 := norm_pow_lt h two_ne_zero
  have hp := cube_prod ω q (q ^ 2) hω h2
  have ho := odd_pair h
  have ho3 := odd_pair (norm_pow_lt h (by decide : (3 : ℕ) ≠ 0))
  norm_num [← pow_mul] at hp ho3
  have hone : P q (q ^ 2) ≠ 0 := by
    rw [ho]
    exact div_ne_zero (euler_ne h) (euler_ne h2)
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (a := -ω * q) (b := -(ω ^ 2) * q)
    (by rw [hb]; exact h2), hb]
  simp only [neg_mul, neg_neg, qPochhammerInfRaw_eq_eulerFunction h2]
  rw [mul_assoc, (eq_div_iff hone).mpr hp, ho, ho3]
  field_simp

private lemma theta_cubic_pair {a b ω : ℂ} (h : ‖a * b‖ < 1)
    (hω : IsPrimitiveRoot ω 3) :
    ramanujanThetaRaw (-ω * a) (-(ω ^ 2) * b) *
        ramanujanThetaRaw (-(ω ^ 2) * a) (-ω * b) * (P a (a * b) * P b (a * b)) =
      E (a * b) ^ 2 * P (a ^ 3) ((a * b) ^ 3) * P (b ^ 3) ((a * b) ^ 3) := by
  have hb : (-ω * a) * (-(ω ^ 2) * b) = a * b := by
    linear_combination (a * b) * hω.pow_eq_one
  have hb' : (-(ω ^ 2) * a) * (-ω * b) = a * b := by
    linear_combination (a * b) * hω.pow_eq_one
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (a := -ω * a) (b := -(ω ^ 2) * b)
      (by rw [hb]; exact h),
    ramanujanThetaRaw_eq_qPochhammerInfRaw (a := -(ω ^ 2) * a) (b := -ω * b)
      (by rw [hb']; exact h)]
  rw [hb, hb']
  simp only [neg_mul, neg_neg, qPochhammerInfRaw_eq_eulerFunction h]
  calc
    _ = E (a * b) ^ 2 * (P (ω * a) (a * b) * P (ω ^ 2 * a) (a * b) * P a (a * b)) *
        (P (ω * b) (a * b) * P (ω ^ 2 * b) (a * b) * P b (a * b)) := by ring
    _ = _ := by rw [cube_prod ω a _ hω h, cube_prod ω b _ hω h]

private lemma theta_pair_thirds {q ω : ℂ} (h : ‖q‖ < 1) (hω : IsPrimitiveRoot ω 3) :
    ramanujanThetaRaw (-ω * q) (-(ω ^ 2) * q ^ 2) *
        ramanujanThetaRaw (-(ω ^ 2) * q) (-ω * q ^ 2) =
      E (q ^ 3) ^ 4 / (E q * E (q ^ 9)) := by
  have h3 := norm_pow_lt h (by decide : (3 : ℕ) ≠ 0)
  have ht := theta_cubic_pair (a := q) (b := q ^ 2)
    (by simpa only [← pow_succ'] using h3) hω
  norm_num [← pow_succ', ← pow_mul] at ht
  rw [mul_assoc (E (q ^ 3) ^ 2), thirds_pair h] at ht
  have hs := thirds_pair h3
  norm_num [← pow_mul] at hs
  rw [hs] at ht
  simp only [neg_mul]
  rw [(eq_div_iff (div_ne_zero (euler_ne h) (euler_ne h3))).mpr ht]
  field_simp

private lemma theta_pair_sixths {q ω : ℂ} (h : ‖q‖ < 1) (hω : IsPrimitiveRoot ω 3) :
    ramanujanThetaRaw (-ω * q) (-(ω ^ 2) * q ^ 5) *
        ramanujanThetaRaw (-(ω ^ 2) * q) (-ω * q ^ 5) =
      E (q ^ 2) * E (q ^ 3) ^ 2 * E (q ^ 18) / (E q * E (q ^ 9)) := by
  have h6 := norm_pow_lt h (by decide : (6 : ℕ) ≠ 0)
  have ht := theta_cubic_pair (a := q) (b := q ^ 5)
    (by simpa only [← pow_succ'] using h6) hω
  norm_num [← pow_succ', ← pow_mul] at ht
  rw [mul_assoc (E (q ^ 6) ^ 2), residue_pair h] at ht
  have hs := residue_pair (norm_pow_lt h (by decide : (3 : ℕ) ≠ 0))
  norm_num [← pow_mul] at hs
  rw [hs] at ht
  simp only [neg_mul]
  rw [(eq_div_iff (div_ne_zero (mul_ne_zero (euler_ne h) (euler_ne h6))
    (mul_ne_zero (euler_ne (norm_pow_lt h two_ne_zero))
      (euler_ne (norm_pow_lt h (by decide)))))).mpr ht]
  field_simp [euler_ne h6]

private lemma analytic_dissection {q : ℂ} (hq : q ≠ 0) (h : ‖q‖ < 1) :
    E (q ^ 9) * E (q ^ 2) ^ 3 * E (q ^ 6) * E (q ^ 12) * E (q ^ 36) =
      E q * E (q ^ 2) * E (q ^ 12) ^ 4 * E (q ^ 18) +
        q * E q * E (q ^ 4) ^ 2 * E (q ^ 6) ^ 2 * E (q ^ 36) ^ 2 := by
  let ω := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hc : q * q ^ 5 = (-ω * q ^ 3) * (-(ω ^ 2) * q ^ 3) := by
    linear_combination -(q ^ 6) * hω.pow_eq_one
  have hp := ramanujanTheta_mul_of_mul_eq hq
    (a := q) (b := q ^ 5) (c := -ω * q ^ 3) (d := -(ω ^ 2) * q ^ 3)
    (by simpa only [← pow_succ'] using norm_pow_lt h (by decide : (6 : ℕ) ≠ 0)) hc
  have he1 : q * (-(ω ^ 2) * q ^ 3) = -(ω ^ 2) * q ^ 4 := by ring
  have he2 : q ^ 5 * (-ω * q ^ 3) = -ω * q ^ 8 := by ring
  have he3 : q * (-ω * q ^ 3) = -ω * q ^ 4 := by ring
  have he4 : q ^ 5 * (-(ω ^ 2) * q ^ 3) = -(ω ^ 2) * q ^ 8 := by ring
  have he5 : q ^ 2 * q ^ 5 * (-(ω ^ 2) * q ^ 3) = -(ω ^ 2) * q ^ 10 := by ring
  have he6 : q ^ 2 * q ^ 5 * (-ω * q ^ 3) = -ω * q ^ 10 := by ring
  have hd (x : ℂ) : (-x * q ^ 3) / q = -x * q ^ 2 := by field_simp
  rw [he1, he2, he3, he4, he5, he6, hd ω, hd (ω ^ 2)] at hp
  have hroot := theta_cube_root (norm_pow_lt h (by decide : (3 : ℕ) ≠ 0)) hω
  have heven := theta_pair_thirds (norm_pow_lt h (by decide : (4 : ℕ) ≠ 0)) hω
  have hodd := theta_pair_sixths (norm_pow_lt h two_ne_zero) hω
  norm_num [← pow_mul] at hroot heven hodd
  simp only [neg_mul] at hp
  rw [mul_comm (ramanujanThetaRaw (-(ω ^ 2 * q ^ 4)) (-(ω * q ^ 8))),
    mul_assoc q, heven, hodd, theta_positive h, hroot] at hp
  have hn (k : ℕ) (hk : k ≠ 0) : E (q ^ k) ≠ 0 := euler_ne (norm_pow_lt h hk)
  field_simp [euler_ne h, hn 2 (by decide), hn 3 (by decide), hn 4 (by decide),
    hn 6 (by decide), hn 18 (by decide), hn 36 (by decide)] at hp
  linear_combination hp

end f9_div_f1_two_dissection

@[expose] public section

local notation "𝔣" => qEulerProduct

open one_div_f1_pow_four_eight_twelve_two_dissection f9_div_f1_two_dissection in
/-- **The 2-dissection of $f_9/f_1$.** Write $f_k = (q^k; q^k)_\infty$ for the Euler products. In
the ring of integer power series in $q$,
$$
f_9 f_2^3 f_6 f_{12} f_{36} = f_1 f_2 f_{12}^4 f_{18} + q f_1 f_4^2 f_6^2 f_{36}^2.
$$
Since each $f_k$ with $k \ge 1$ has constant term $1$ and is therefore invertible, this is the
identity $f_9 / f_1 = f_{12}^3 f_{18} / (f_2^2 f_6 f_{36}) + q f_4^2 f_6 f_{36} / (f_2^3 f_{12})$
with both sides multiplied by $f_1 f_2^3 f_6 f_{12} f_{36}$.

Source: Manjil P. Saikia and James A. Sellers, *Generalizing Recent Results of Kathiravan,
Majumdar, Sangale, and Srinivas on `(ℓ, k)`-regular Partitions*, Journal of Integer Sequences
28 (2025), Article 25.6.1, Lemma 7 (`jis-2025-25.6.1-lem-7`). -/
public theorem f9_div_f1_two_dissection :
    𝔣 9 * 𝔣 2 ^ 3 * 𝔣 6 * 𝔣 12 * 𝔣 36 =
      𝔣 1 * 𝔣 2 * 𝔣 12 ^ 4 * 𝔣 18 + X * 𝔣 1 * 𝔣 4 ^ 2 * 𝔣 6 ^ 2 * 𝔣 36 ^ 2
    := by
  have h1 := represents_euler 1 one_ne_zero
  simp only [pow_one] at h1
  have h2 := represents_euler 2 two_ne_zero
  have h4 := represents_euler 4 (by decide)
  have h6 := represents_euler 6 (by decide)
  have h9 := represents_euler 9 (by decide)
  have h12 := represents_euler 12 (by decide)
  have h18 := represents_euler 18 (by decide)
  have h36 := represents_euler 36 (by decide)
  have hlhs := (((h9.mul (h2.pow 3)).mul h6).mul h12).mul h36
  have heven := ((h1.mul h2).mul (h12.pow 4)).mul h18
  have hodd := (((represents_X.mul h1).mul (h4.pow 2)).mul (h6.pow 2)).mul (h36.pow 2)
  exact hlhs.eq_of_eval (heven.add hodd) fun _ ↦ analytic_dissection

end

end MetaMathlibExt
