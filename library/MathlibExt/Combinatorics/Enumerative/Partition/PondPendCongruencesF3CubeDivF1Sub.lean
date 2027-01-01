/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProduct

/-!
# The 2-dissection of the Euler quotient `f₃³ / f₁`

The theorem `f3_cube_div_f1_sub` is the denominator-cleared Euler-product identity.
Its proof specializes Ramanujan's theta product identity at `(q, q⁵)` and `(-q³, -q³)`,
evaluates the theta factors by the Jacobi triple product, and transfers the identity from
nonzero complex numbers of norm less than one to integer formal power series.

Statements from James A. Sellers, *Elementary Proofs of Congruences for POND and PEND
Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

open one_div_f1_pow_four_eight_twelve_two_dissection (euler_ne represents_euler represents_X)

local notation "𝔣" => qEulerProduct

private noncomputable abbrev E (q : ℂ) (k : ℕ) := eulerFunction (q ^ k)

private lemma norm_pow_small (q : ℂ) (h : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) h hk

private lemma E_nonzero (q : ℂ) (h : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) : E q k ≠ 0 :=
  euler_ne (norm_pow_small q h k hk)

local notation "P" => QPochhammer.qPochhammerInfRaw

private lemma poch_pair (a q : ℂ) (h : ‖q‖ < 1) :
    P a q * P (-a) q = P (a ^ 2) (q ^ 2) := by
  have hp := (QPochhammer.hasProd_qPochhammerInf a q h).mul
    (QPochhammer.hasProd_qPochhammerInf (-a) q h)
  apply hp.unique
  exact (QPochhammer.hasProd_qPochhammerInf (a ^ 2) (q ^ 2)
    (norm_pow_small q h 2 two_ne_zero)).congr_fun fun n => by ring

private lemma poch_odd_minus (q : ℂ) (h : ‖q‖ < 1) :
    P q (q ^ 2) = E q 1 / E q 2 := by
  have hs := QPochhammer.qPochhammerInfRaw_split q q h 2
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one] at hs
  rw [← pow_two] at hs
  rw [QPochhammer.qPochhammerInfRaw_eq_eulerFunction h,
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (norm_pow_small q h 2 two_ne_zero)] at hs
  apply (eq_div_iff (E_nonzero q h 2 two_ne_zero)).mpr
  simpa only [E, pow_one] using hs.symm

private lemma poch_odd_plus (q : ℂ) (h : ‖q‖ < 1) :
    P (-q) (q ^ 2) = E q 2 ^ 2 / (E q 1 * E q 4) := by
  have hs := poch_pair q (q ^ 2) (norm_pow_small q h 2 two_ne_zero)
  rw [poch_odd_minus q h,
    poch_odd_minus (q ^ 2) (norm_pow_small q h 2 two_ne_zero)] at hs
  simp only [E, pow_one, ← pow_mul, Nat.reduceMul] at hs ⊢
  field_simp [euler_ne h, E_nonzero q h 2 two_ne_zero,
    E_nonzero q h 4 (by decide)] at hs ⊢
  linear_combination hs

private lemma poch_odd_split (s q : ℂ) (h : ‖q‖ < 1) :
    P (s * q) (q ^ 2) =
      P (s * q) (q ^ 6) * P (s * q ^ 3) (q ^ 6) * P (s * q ^ 5) (q ^ 6) := by
  have hs := QPochhammer.qPochhammerInfRaw_split (s * q) (q ^ 2)
    (norm_pow_small q h 2 two_ne_zero) 3
  simpa only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, mul_one, ← pow_mul, Nat.reduceMul, mul_assoc, ← pow_succ',
    Nat.reduceAdd, pow_one] using hs

private lemma theta_powers (s q : ℂ) (h : ‖q‖ < 1) (hs : s * s = 1)
    (a b : ℕ) (hab : a + b ≠ 0) :
    ramanujanThetaRaw (s * q ^ a) (s * q ^ b) =
      E q (a + b) * P (-(s * q ^ a)) (q ^ (a + b)) *
        P (-(s * q ^ b)) (q ^ (a + b)) := by
  have he : (s * q ^ a) * (s * q ^ b) = q ^ (a + b) := by
    rw [mul_mul_mul_comm, hs, one_mul, pow_add]
  have ht := ramanujanThetaRaw_eq_qPochhammerInfRaw
    (a := s * q ^ a) (b := s * q ^ b) (he ▸ norm_pow_small q h (a + b) hab)
  rw [he, QPochhammer.qPochhammerInfRaw_eq_eulerFunction
    (norm_pow_small q h (a + b) hab)] at ht
  exact ht

private lemma theta_four_eight (q : ℂ) (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-q ^ 4) (-q ^ 8) = E q 4 := by
  have ht := theta_powers (-1) q h (by norm_num) 4 8 (by decide)
  have hs := QPochhammer.qPochhammerInfRaw_split (q ^ 4) (q ^ 4)
    (norm_pow_small q h 4 (by decide)) 3
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    mul_one, ← pow_mul, Nat.reduceMul, ← pow_add, Nat.reduceAdd] at hs
  rw [QPochhammer.qPochhammerInfRaw_eq_eulerFunction
    (norm_pow_small q h 4 (by decide)),
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction
      (norm_pow_small q h 12 (by decide))] at hs
  simp only [neg_one_mul, neg_neg, Nat.reduceAdd] at ht
  rw [ht]
  dsimp only [E] at hs ⊢
  linear_combination -hs

private lemma theta_three_three (q : ℂ) (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-q ^ 3) (-q ^ 3) = E q 3 ^ 2 / E q 6 := by
  have ht := theta_powers (-1) q h (by norm_num) 3 3 (by decide)
  simp only [neg_one_mul, neg_neg, Nat.reduceAdd] at ht
  have hm := poch_odd_minus (q ^ 3) (norm_pow_small q h 3 (by decide))
  simp only [E, pow_one, ← pow_mul, Nat.reduceMul] at hm
  rw [ht, hm]
  field_simp [E_nonzero q h 6 (by decide)]

private lemma theta_two_ten (q : ℂ) (h : ‖q‖ < 1) :
    ramanujanThetaRaw (-q ^ 2) (-q ^ 10) =
      E q 2 * E q 12 ^ 2 / (E q 4 * E q 6) := by
  have ht := theta_powers (-1) q h (by norm_num) 2 10 (by decide)
  simp only [neg_one_mul, neg_neg, Nat.reduceAdd] at ht
  have hs := poch_odd_split 1 (q ^ 2) (norm_pow_small q h 2 two_ne_zero)
  simp only [one_mul, ← pow_mul, Nat.reduceMul] at hs
  have hm2 := poch_odd_minus (q ^ 2) (norm_pow_small q h 2 two_ne_zero)
  have hm6 := poch_odd_minus (q ^ 6) (norm_pow_small q h 6 (by decide))
  simp only [E, pow_one, ← pow_mul, Nat.reduceMul] at hm2 hm6
  rw [hm2, hm6] at hs
  rw [ht]
  dsimp only [E] at hs ⊢
  field_simp [E_nonzero q h 4 (by decide), E_nonzero q h 6 (by decide),
    E_nonzero q h 12 (by decide)] at hs ⊢
  linear_combination -hs

private lemma theta_one_five (q : ℂ) (h : ‖q‖ < 1) :
    ramanujanThetaRaw q (q ^ 5) =
      E q 2 ^ 2 * E q 3 * E q 12 / (E q 1 * E q 4 * E q 6) := by
  have ht := theta_powers 1 q h (by norm_num) 1 5 (by decide)
  simp only [one_mul, pow_one, Nat.reduceAdd] at ht
  have hs := poch_odd_split (-1) q h
  simp only [neg_one_mul] at hs
  have hp1 := poch_odd_plus q h
  have hp3 := poch_odd_plus (q ^ 3) (norm_pow_small q h 3 (by decide))
  simp only [E, pow_one, ← pow_mul, Nat.reduceMul] at hp3
  rw [hp1, hp3] at hs
  rw [ht]
  dsimp only [E] at hs ⊢
  field_simp [euler_ne h, E_nonzero q h 3 (by decide),
    E_nonzero q h 4 (by decide), E_nonzero q h 6 (by decide),
    E_nonzero q h 12 (by decide)] at hs ⊢
  linear_combination -hs

private lemma analytic_dissection (q : ℂ) (hq : q ≠ 0) (h : ‖q‖ < 1) :
    E q 2 ^ 2 * E q 3 ^ 3 * E q 4 * E q 12 -
      q * E q 1 * E q 2 ^ 2 * E q 12 ^ 4 = E q 1 * E q 4 ^ 4 * E q 6 ^ 2 := by
  have ht := ramanujanTheta_mul_of_mul_eq (a := q) (b := q ^ 5)
    (c := -q ^ 3) (d := -q ^ 3) hq
    (by simpa only [← pow_succ'] using norm_pow_small q h 6 (by decide)) (by ring)
  have h4 : q * -q ^ 3 = -q ^ 4 := by ring
  have h8 : q ^ 5 * -q ^ 3 = -q ^ 8 := by ring
  have h2 : -q ^ 3 / q = -q ^ 2 := by field_simp
  have h10 : q ^ 2 * q ^ 5 * -q ^ 3 = -q ^ 10 := by ring
  rw [h4, h8, h2, h10, theta_one_five q h, theta_three_three q h,
    theta_four_eight q h, theta_two_ten q h] at ht
  field_simp [E_nonzero q h 1 one_ne_zero, E_nonzero q h 4 (by decide),
    E_nonzero q h 6 (by decide)] at ht
  linear_combination ht

/-- **2-dissection of $f_3^3 / f_1$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_2^2 f_3^3 f_4 f_{12} - q f_1 f_2^2 f_{12}^4 = f_1 f_4^4 f_6^2$.

This is the denominator-cleared form of
$f_3^3 / f_1 - q f_{12}^3 / f_4 = f_4^3 f_6^2 / (f_2^2 f_{12})$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 15 (`jis-2024-24.4.7-lem-15`). -/
public theorem f3_cube_div_f1_sub :
    𝔣 2 ^ 2 * 𝔣 3 ^ 3 * 𝔣 4 * 𝔣 12
      - X * 𝔣 1 * 𝔣 2 ^ 2 * 𝔣 12 ^ 4 =
      𝔣 1 * 𝔣 4 ^ 4 * 𝔣 6 ^ 2
    := by
  have h1 := represents_euler 1 one_ne_zero
  have h2 := represents_euler 2 two_ne_zero
  have h3 := represents_euler 3 (by decide)
  have h4 := represents_euler 4 (by decide)
  have h6 := represents_euler 6 (by decide)
  have h12 := represents_euler 12 (by decide)
  have hleft := (((h2.pow 2).mul (h3.pow 3)).mul h4).mul h12
  have hcorr := ((represents_X.mul h1).mul (h2.pow 2)).mul (h12.pow 4)
  have hright := (h1.mul (h4.pow 4)).mul (h6.pow 2)
  exact sub_eq_of_eq_add (hleft.eq_of_eval (hright.add hcorr) fun q hq h ↦
    eq_add_of_sub_eq (analytic_dissection q hq h))

end

end MetaMathlibExt
