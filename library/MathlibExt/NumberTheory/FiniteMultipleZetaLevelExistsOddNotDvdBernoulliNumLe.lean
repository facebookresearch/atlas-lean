/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.FLT.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import MathlibExt.NumberTheory.WieferichPrime
public import MathlibExt.NumberTheory.FiniteMultipleZetaLevelColoredFiniteMZVOneEqPowMulSumProd
public import MathlibExt.NumberTheory.FiniteMultipleZetaLevelExistsBoundBernoulliIffFiniteIInter
public import MathlibExt.NumberTheory.FiniteMultipleZetaLevelFermatQuotientTwo
public import MathlibExt.NumberTheory.FiniteMultipleZetaLevelExistsBoundFermatQuotientIffFiniteIInter
public import MathlibExt.NumberTheory.FiniteMultipleZetaLevelReversal
public import MathlibExt.NumberTheory.FiniteMultipleZetaLevelTwoMulColoredFiniteMZVTwelve

import Mathlib.NumberTheory.BernoulliPolynomials
import MathlibExt.NumberTheory.Bernoulli.TruncatedSumModPrime
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
# A small odd index with nondivisible Bernoulli numerator

This module proves `MetaMathlibExt.exists_odd_not_dvd_bernoulli_num_le`.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Polynomial

section Helpers

private noncomputable def reduction (p : ℕ) [Fact p.Prime] :
    (Rat.padicValuation p).integer →+* ZMod p where
  toFun x := (x.val : ZMod p)
  map_zero' := Rat.cast_zero
  map_one' := Rat.cast_one
  map_add' x y := Rat.cast_add_of_ne_zero
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (Rat.padicValuation_le_one_iff.mp x.property))
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (Rat.padicValuation_le_one_iff.mp y.property))
  map_mul' x y := Rat.cast_mul_of_ne_zero
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (Rat.padicValuation_le_one_iff.mp x.property))
    (mt (ZMod.natCast_eq_zero_iff _ _).mp (Rat.padicValuation_le_one_iff.mp y.property))

private lemma bernoulli_integral (p n : ℕ) [Fact p.Prime] (hn : n + 1 < p) :
    Rat.padicValuation p (bernoulli n) ≤ 1 := by
  by_cases h : n = 1
  · rw [h, _root_.bernoulli_one, Rat.padicValuation_le_one_iff]
    norm_num
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  · rw [bernoulli_eq_bernoulli'_of_ne_one h]
    exact padicValuation_bernoulli'_le_one n hn

private lemma coefficients_integral (p n : ℕ) [Fact p.Prime] (hn : n + 1 < p) :
    (↑(Polynomial.bernoulli n).coeffs : Set ℚ) ⊆ (Rat.padicValuation p).integer := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hx
  rw [Polynomial.coeff_bernoulli]
  split_ifs with hi
  · exact (Rat.padicValuation p).integer.mul_mem
      (bernoulli_integral p (n - i) (by omega)) (natCast_mem _ _)
  · exact (Rat.padicValuation p).integer.zero_mem

private noncomputable def integralPolynomial (p n : ℕ) [Fact p.Prime]
    (hn : n + 1 < p) : Polynomial (Rat.padicValuation p).integer :=
  (Polynomial.bernoulli n).toSubring _ (coefficients_integral p n hn)

private lemma integralPolynomial_map (p n : ℕ) [Fact p.Prime] (hn : n + 1 < p) :
    (integralPolynomial p n hn).map (Rat.padicValuation p).integer.subtype =
      Polynomial.bernoulli n :=
  Polynomial.map_toSubring _ _ _

private noncomputable def reducedPolynomial (p n : ℕ) [Fact p.Prime]
    (hn : n + 1 < p) : Polynomial (ZMod p) :=
  (integralPolynomial p n hn).map (reduction p)

private lemma reducedPolynomial_coeff (p n i : ℕ) [Fact p.Prime] (hn : n + 1 < p) :
    (reducedPolynomial p n hn).coeff i =
      if i ≤ n then (bernoulli (n - i) : ZMod p) * (n.choose i : ZMod p) else 0 := by
  have hc := congrArg (fun f => f.coeff i) (integralPolynomial_map p n hn)
  simp only [Polynomial.coeff_map] at hc
  change ((integralPolynomial p n hn).coeff i).val = (Polynomial.bernoulli n).coeff i at hc
  rw [reducedPolynomial, Polynomial.coeff_map]
  change (((integralPolynomial p n hn).coeff i).val : ZMod p) = _
  rw [hc, Polynomial.coeff_bernoulli]
  split_ifs with hi
  · rw [Rat.cast_mul_of_ne_zero]
    · simp
    · exact mt (ZMod.natCast_eq_zero_iff _ _).mp
        (Rat.padicValuation_le_one_iff.mp (bernoulli_integral p (n - i) (by omega)))
    · simp
  · simp

private lemma reducedPolynomial_reflection (p n : ℕ) [Fact p.Prime]
    (hn : n + 1 < p) (ho : Odd n) :
    (reducedPolynomial p n hn).comp (1 - X) = -reducedPolynomial p n hn := by
  have h : (integralPolynomial p n hn).comp (1 - X) = -integralPolynomial p n hn := by
    apply Polynomial.map_injective (Rat.padicValuation p).integer.subtype Subtype.val_injective
    simpa only [Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_neg, integralPolynomial_map, ho.neg_one_pow,
      neg_one_mul] using Polynomial.bernoulli_comp_one_sub_X n
  have h' := congrArg (Polynomial.map (reduction p)) h
  simpa only [reducedPolynomial, Polynomial.map_comp, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_neg] using h'

private lemma reducedPolynomial_degree (p n : ℕ) [Fact p.Prime] (hn : n + 1 < p) :
    (reducedPolynomial p n hn).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [reducedPolynomial_coeff, ite_eq_right (by omega)]
  · rw [reducedPolynomial_coeff, ite_eq_left le_rfl, Nat.sub_self, _root_.bernoulli_zero,
      Nat.choose_self]
    simp

private lemma factor_at_endpoints {K : Type*} [Field K] (f : Polynomial K) (r : ℕ)
    (hf : f.comp (1 - X) = -f) (h0 : X ^ r ∣ f) :
    X ^ r * (X - 1) ^ r ∣ f := by
  have h1 : (1 - X) ^ r ∣ f := by
    obtain ⟨g, hg⟩ := h0
    have h := congrArg (fun q : Polynomial K => q.comp (1 - X)) hg
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, hf] at h
    exact ⟨-g.comp (1 - X), by rw [mul_neg, ← h, neg_neg]⟩
  have h2 : (X - 1) ^ r ∣ f :=
    dvd_trans (show (X - 1 : Polynomial K) ^ r ∣ (1 - X) ^ r from
      ⟨(-1) ^ r, by rw [← mul_pow]; congr 1; ring⟩) h1
  have hc : IsCoprime (X : Polynomial K) (X - 1) :=
    ⟨1, -1, by ring⟩
  exact hc.pow.mul_dvd h0 h2

private lemma reverse_one_sub_X_pow {K : Type*} [Field K] (r : ℕ) :
    ((1 - X : Polynomial K) ^ r).reverse = (X - 1) ^ r := by
  induction r with
  | zero =>
    simp only [pow_zero]
    rw [show (1 : Polynomial K) = C (1 : K) by simp, Polynomial.reverse_C]
  | succ r ih =>
    rw [pow_succ, Polynomial.reverse_mul_of_domain, ih, pow_succ]
    congr 1
    ext i
    rw [Polynomial.coeff_reverse]
    have hd : (1 - X : Polynomial K).natDegree = 1 := by
      rw [show (1 - X : Polynomial K) = -(X - C (1 : K)) by simp,
        Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    rw [hd]
    by_cases h0 : i = 0
    · subst i
      rw [Polynomial.revAt_zero]
      norm_num [Polynomial.coeff_one]
    · by_cases h1 : i = 1
      · subst i
        rw [Polynomial.revAt_le le_rfl]
        norm_num [Polynomial.coeff_one]
      · rw [Polynomial.revAt_eq_self_of_lt (by omega)]
        simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X,
          ite_eq_right h0, ite_eq_right (Ne.symm h0),
           ite_eq_right h1, ite_eq_right (Ne.symm h1), sub_zero]

private lemma reverse_X_sub_one_pow {K : Type*} [Field K] (r : ℕ) :
    ((X - 1 : Polynomial K) ^ r).reverse = (1 - X) ^ r := by
  have h := reverse_one_sub_X_pow (K := K) r
  rw [show (X - 1 : Polynomial K) ^ r = (-1) ^ r * (1 - X) ^ r by
    rw [show (X - 1 : Polynomial K) = (-1) * (1 - X) by ring, mul_pow],
    Polynomial.reverse_mul_of_domain, h]
  have hc : ((-1 : Polynomial K) ^ r).reverse = (-1) ^ r := by
    rw [show (-1 : Polynomial K) ^ r = C ((-1 : K) ^ r) by simp,
      Polynomial.reverse_C]
  rw [hc, show (X - 1 : Polynomial K) ^ r = (-1) ^ r * (1 - X) ^ r by
    rw [show (X - 1 : Polynomial K) = (-1) * (1 - X) by ring, mul_pow],
    ← mul_assoc, ← mul_pow]
  simp

private lemma reversed_factor {K : Type*} [Field K] (f : Polynomial K) (r : ℕ)
    (hd : f.natDegree = 2 * r + 3) (hf : f.comp (1 - X) = -f)
    (h0 : X ^ r ∣ f) :
    ∃ q : Polynomial K, q.natDegree ≤ 3 ∧ f.reverse = (1 - X) ^ r * q := by
  obtain ⟨q, hq⟩ := factor_at_endpoints f r hf h0
  have hn : q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    rw [hq, Polynomial.natDegree_zero] at hd
    omega
  have hm : (X ^ r * (X - 1) ^ r : Polynomial K).Monic :=
    (Polynomial.monic_X_pow r).mul ((Polynomial.monic_X_sub_C (1 : K)).pow r)
  have ha : (X ^ r * (X - 1) ^ r : Polynomial K).natDegree = 2 * r := by
    change (X ^ r * (X - C (1 : K)) ^ r).natDegree = 2 * r
    rw [(Polynomial.monic_X_pow r).natDegree_mul
      ((Polynomial.monic_X_sub_C (1 : K)).pow r), Polynomial.natDegree_X_pow,
      (Polynomial.monic_X_sub_C (1 : K)).natDegree_pow, Polynomial.natDegree_X_sub_C]
    omega
  have hqd : q.natDegree = 3 := by
    rw [hq, hm.natDegree_mul' hn, ha] at hd
    omega
  refine ⟨q.reverse, q.reverse_natDegree_le.trans hqd.le, ?_⟩
  rw [hq, mul_assoc, Polynomial.reverse_X_pow_mul, Polynomial.reverse_mul_of_domain,
    reverse_X_sub_one_pow]

private lemma coeff_one_sub_pow {K : Type*} [Field K] (r i : ℕ) :
    ((1 - X : Polynomial K) ^ r).coeff i = (r.choose i : K) * (-1) ^ i := by
  have h : (1 - X : Polynomial K) ^ r =
      ((X + 1) ^ r).comp (C (-1) * X) := by
    simp only [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.C_neg, Polynomial.C_1, neg_one_mul]
    congr 1
    ring
  rw [h, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_X_add_one_pow]

private lemma choose_small {K : Type*} [Field K] (n : ℕ) (hn : 4 ≤ n) :
    (2 : K) * (n.choose 2 : K) = (n : K) * (n - 1 : K) ∧
    (6 : K) * (n.choose 3 : K) = (n : K) * (n - 1 : K) * (n - 2 : K) ∧
    (24 : K) * (n.choose 4 : K) =
      (n : K) * (n - 1 : K) * (n - 2 : K) * (n - 3 : K) := by
  have h1 := congrArg (fun m : ℕ => (m : K)) (Nat.choose_succ_right_eq n 1)
  have h2 := congrArg (fun m : ℕ => (m : K)) (Nat.choose_succ_right_eq n 2)
  have h3 := congrArg (fun m : ℕ => (m : K)) (Nat.choose_succ_right_eq n 3)
  simp only [Nat.cast_mul, Nat.choose_one_right] at h1 h2 h3
  norm_num only at h1 h2 h3
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
  rw [Nat.cast_sub (by omega : 2 ≤ n)] at h2
  rw [Nat.cast_sub (by omega : 3 ≤ n)] at h3
  norm_num only [Nat.cast_ofNat] at h2 h3
  refine ⟨by linear_combination h1, ?_, ?_⟩
  · linear_combination 2 * h2 + ((n : K) - 2) * h1
  · linear_combination 6 * h3 + 2 * ((n : K) - 3) * h2 +
      ((n : K) - 3) * ((n : K) - 2) * h1

private lemma product_coefficients {K : Type*} [Field K] (f q : Polynomial K) (r : ℕ)
    (h : f = (1 - X) ^ r * q) (hq : q.natDegree ≤ 3) :
    f.coeff 0 = q.coeff 0 ∧
    f.coeff 1 = q.coeff 1 - (r : K) * q.coeff 0 ∧
    f.coeff 2 = q.coeff 2 - (r : K) * q.coeff 1 + (r.choose 2 : K) * q.coeff 0 ∧
    f.coeff 3 = q.coeff 3 - (r : K) * q.coeff 2 + (r.choose 2 : K) * q.coeff 1 -
      (r.choose 3 : K) * q.coeff 0 ∧
    f.coeff 4 = -(r : K) * q.coeff 3 + (r.choose 2 : K) * q.coeff 2 -
      (r.choose 3 : K) * q.coeff 1 + (r.choose 4 : K) * q.coeff 0 := by
  have hz : q.coeff 4 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [h, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    coeff_one_sub_pow]
  norm_num [Finset.sum_range_succ, hz, Nat.choose_one_right]
  ring_nf
  simp

private lemma prime_cast_ne_zero {p : ℕ} [Fact p.Prime] {d : ℕ}
    (hd : 0 < d) (hdp : d < p) : (d : ZMod p) ≠ 0 := by
  exact mt (ZMod.natCast_eq_zero_iff _ p).mp (Nat.not_dvd_of_pos_of_lt hd hdp)

private lemma top_coefficients (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) :
    let f := (reducedPolynomial p (p - 2) (by omega)).reverse
    f.coeff 0 = 1 ∧ f.coeff 1 = 1 ∧ f.coeff 2 = 1 / 2 ∧
      f.coeff 3 = 0 ∧ f.coeff 4 = -1 / 6 := by
  have h2 : (2 : ZMod p) ≠ 0 := prime_cast_ne_zero (d := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := prime_cast_ne_zero (d := 3) (by decide) (by omega)
  have h5 : (5 : ZMod p) ≠ 0 := prime_cast_ne_zero (d := 5) (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    convert mul_ne_zero h2 h3 using 1
    norm_num
  have h24 : (24 : ZMod p) ≠ 0 := by
    convert mul_ne_zero (pow_ne_zero 3 h2) h3 using 1
    norm_num
  have h30 : (30 : ZMod p) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero h2 h3) h5 using 1
    norm_num
  have hn : ((p - 2 : ℕ) : ZMod p) = -2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ p), ZMod.natCast_self]
    norm_num
  obtain ⟨ha, hb, hc⟩ := choose_small (K := ZMod p) (p - 2) (by omega)
  rw [hn] at ha hb hc
  norm_num at ha hb hc
  have hc2 : ((p - 2).choose 2 : ZMod p) = 3 := by
    apply mul_left_cancel₀ h2
    linear_combination ha
  have hc3 : ((p - 2).choose 3 : ZMod p) = -4 := by
    apply mul_left_cancel₀ h6
    linear_combination hb
  have hc4 : ((p - 2).choose 4 : ZMod p) = 5 := by
    apply mul_left_cancel₀ h24
    linear_combination hc
  have hf (i : ℕ) (hi : i ≤ p - 2) :
      (reducedPolynomial p (p - 2) (by omega)).reverse.coeff i =
        (bernoulli i : ZMod p) * ((p - 2).choose i : ZMod p) := by
    rw [Polynomial.coeff_reverse, reducedPolynomial_degree, Polynomial.revAt_le hi,
      reducedPolynomial_coeff, ite_eq_left (by omega), Nat.sub_sub_self hi,
      Nat.choose_symm (by omega)]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hf 0 (by omega)]
    simp
  · rw [hf 1 (by omega), Nat.choose_one_right, hn, _root_.bernoulli_one]
    norm_num [Rat.cast_def]
    field_simp [h2, h6, h30]
  · rw [hf 2 (by omega), hc2, bernoulli_two]
    norm_num [Rat.cast_def]
    field_simp [h2, h6, h30]
    ring
  · rw [hf 3 (by omega), bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide)]
    simp
  · rw [hf 4 (by omega), hc4, bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1),
      bernoulli'_four]
    norm_num [Rat.cast_def]
    field_simp [h2, h6, h30]
    ring

-- The fifth coefficient rules out a cubic quotient unless the characteristic divides 161.
private lemma cubic_contradiction (p r : ℕ) [Fact p.Prime] (hp : 17 ≤ p)
    (hr : 2 * r + 5 = p) (f q : Polynomial (ZMod p)) (hq : q.natDegree ≤ 3)
    (hf : f = (1 - X) ^ r * q)
    (h0 : f.coeff 0 = 1) (h1 : f.coeff 1 = 1) (h2 : f.coeff 2 = 1 / 2)
    (h3 : f.coeff 3 = 0) (h4 : f.coeff 4 = -1 / 6) : (161 : ZMod p) = 0 := by
  have hn2 : (2 : ZMod p) ≠ 0 := prime_cast_ne_zero (d := 2) (by decide) (by omega)
  have hn3 : (3 : ZMod p) ≠ 0 := prime_cast_ne_zero (d := 3) (by decide) (by omega)
  have hr' : (r : ZMod p) = -5 / 2 := by
    apply (eq_div_iff hn2).mpr
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hr
    push_cast at h
    rw [ZMod.natCast_self] at h
    linear_combination h
  have hn6 : (6 : ZMod p) ≠ 0 := by
    convert mul_ne_zero hn2 hn3 using 1
    norm_num
  have hn8 : (8 : ZMod p) ≠ 0 := by
    convert pow_ne_zero 3 hn2 using 1
    norm_num
  have hn16 : (16 : ZMod p) ≠ 0 := by
    convert pow_ne_zero 4 hn2 using 1
    norm_num
  have hn128 : (128 : ZMod p) ≠ 0 := by
    convert pow_ne_zero 7 hn2 using 1
    norm_num
  obtain ⟨c2, c3, c4⟩ := choose_small (K := ZMod p) r (by omega)
  rw [hr'] at c2 c3 c4
  field_simp [hn2] at c2 c3 c4
  obtain ⟨a0, a1, a2, a3, a4⟩ := product_coefficients f q r hf hq
  rw [h0] at a0
  rw [h1, hr', ← a0] at a1
  rw [h2, hr', ← a0] at a2
  rw [h3, hr', ← a0] at a3
  rw [h4, hr', ← a0] at a4
  field_simp [hn2, hn6] at a1 a2 a3 a4
  have b2 : ((r.choose 2 : ℕ) : ZMod p) = 35 / 8 := by
    apply (eq_div_iff hn8).mpr
    linear_combination c2
  have b3 : ((r.choose 3 : ℕ) : ZMod p) = -105 / 16 := by
    apply (eq_div_iff hn16).mpr
    apply mul_left_cancel₀ hn3
    linear_combination c3
  have b4 : ((r.choose 4 : ℕ) : ZMod p) = 1155 / 128 := by
    apply (eq_div_iff hn128).mpr
    apply mul_left_cancel₀ hn3
    linear_combination c4
  rw [b2] at a2 a3 a4
  rw [b3] at a3 a4
  rw [b4] at a4
  field_simp [hn8, hn16, hn128] at a2 a3 a4
  have a2' : (4 : ZMod p) = 8 * q.coeff 2 + 20 * q.coeff 1 + 35 := by
    apply mul_left_cancel₀ hn2
    linear_combination a2
  have a3' : (0 : ZMod p) =
      16 * q.coeff 3 + 40 * q.coeff 2 + 70 * q.coeff 1 + 105 := by
    apply mul_left_cancel₀ hn16
    linear_combination a3
  have hn512 : (512 : ZMod p) ≠ 0 := by
    convert pow_ne_zero 9 hn2 using 1
    norm_num
  have a4' : (-64 : ZMod p) =
      960 * q.coeff 3 + 1680 * q.coeff 2 + 2520 * q.coeff 1 + 3465 := by
    apply mul_left_cancel₀ hn512
    linear_combination a4
  linear_combination a4' - 60 * a3' + 90 * a2' - 60 * a1

private lemma low_coefficients_vanish (p r : ℕ) (hp : p.Prime) (hp17 : 17 ≤ p)
    [Fact p.Prime] (hr : 2 * r + 5 = p)
    (hv : ∀ k, Odd k → 3 ≤ k →
      k ≤ (if p % 4 = 1 then (p - 3) / 2 else (p - 5) / 2) →
        (p : ℤ) ∣ (bernoulli' (p - k)).num) :
    X ^ r ∣ reducedPolynomial p (p - 2) (by omega) := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  rw [reducedPolynomial_coeff, ite_eq_left (by omega)]
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  rcases Nat.even_or_odd (p - 2 - i) with he | ho
  · obtain ⟨b, hb⟩ := he
    have hk : Odd (i + 2) := ⟨a - b, by omega⟩
    have hk3 : 3 ≤ i + 2 := by omega
    have hkb : i + 2 ≤ if p % 4 = 1 then (p - 3) / 2 else (p - 5) / 2 := by
      obtain ⟨c, hc⟩ := hk
      split_ifs with hmod <;> omega
    have hv' := hv (i + 2) hk hk3 hkb
    rw [show p - (i + 2) = p - 2 - i by omega] at hv'
    rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), Rat.cast_def,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hv', zero_div, zero_mul]
  · rw [bernoulli_eq_zero_of_odd ho (by omega)]
    simp

private lemma small_bernoulli_values :
    bernoulli' 8 = -1 / 30 ∧ bernoulli' 10 = 5 / 66 ∧
      bernoulli' 20 = -174611 / 330 := by
  have h5 : bernoulli' 5 = 0 := by
    exact bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h6 : bernoulli' 6 = 1 / 42 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, h5]
  have h7 : bernoulli' 7 = 0 := by
    exact bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h8 : bernoulli' 8 = -1 / 30 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, h5, h6, h7]
  have h9 : bernoulli' 9 = 0 := by
    exact bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h10 : bernoulli' 10 = 5 / 66 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, h5, h6, h7, h8, h9]
  have h11 : bernoulli' 11 = 0 := by
    exact bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h12 : bernoulli' 12 = -691 / 2730 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, h5, h6, h7, h8, h9, h10, h11]
  have h13 : bernoulli' 13 = 0 := by
    exact bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h14 : bernoulli' 14 = 7 / 6 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  have h15 : bernoulli' 15 = 0 := by
    exact bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h16 : bernoulli' 16 = -3617 / 510 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  have h17 : bernoulli' 17 = 0 := by
    exact bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h18 : bernoulli' 18 = 43867 / 798 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      h15, h16, h17]
  have h19 : bernoulli' 19 = 0 := by
    exact bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h20 : bernoulli' 20 = -174611 / 330 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
      h15, h16, h17, h18, h19]
  exact ⟨h8, h10, h20⟩

end Helpers

/-- **A small odd $k$ with $p \nmid B_{p-k}$.** For every prime $p \ge 11$ there is an odd
integer $k \ge 3$ such that $p$ does not divide the numerator of the Bernoulli number $B_{p-k}$
and $k \le (p-3)/2$ if $p \equiv 1 \pmod 4$, while $k \le (p-5)/2$ if
$p \equiv 3 \pmod 4$.

Equivalently, the least such odd $k$ is at most this bound. Since $p - k$ is even and at least
$2$, the convention for $B_1$ does not matter.

Source: Seki, *Regular Primes, Non-Wieferich Primes, and Finite Multiple Zeta Values of
Level N*, INTEGERS 24 (2024), Article A22, Proposition 5 (`integers-2024-A22-prop-5`). -/
public theorem exists_odd_not_dvd_bernoulli_num_le {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    ∃ k, Odd k ∧ 3 ≤ k ∧ ¬ (p : ℤ) ∣ (bernoulli' (p - k)).num ∧
      k ≤ if p % 4 = 1 then (p - 3) / 2 else (p - 5) / 2
    := by
  classical
  obtain ⟨h8, h10, h20⟩ := small_bernoulli_values
  by_cases hs : p < 17
  · have hc : p = 11 ∨ p = 13 := by
      interval_cases p <;> norm_num at hp <;> norm_num
    rcases hc with rfl | rfl
    · refine ⟨3, by decide, by decide, ?_, by decide⟩
      norm_num [h8]
    · refine ⟨3, by decide, by decide, ?_, by decide⟩
      norm_num [h10]
  by_cases he : p = 23
  · subst p
    refine ⟨3, by decide, by decide, ?_, by decide⟩
    norm_num [h20]
  have hp17 : 17 ≤ p := by omega
  let : Fact p.Prime := ⟨hp⟩
  let r := (p - 5) / 2
  have hr : 2 * r + 5 = p := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    dsimp [r]
    omega
  let f := reducedPolynomial p (p - 2) (by omega)
  by_contra h
  have hv (k : ℕ) (hk : Odd k) (hk3 : 3 ≤ k)
      (hkb : k ≤ if p % 4 = 1 then (p - 3) / 2 else (p - 5) / 2) :
      (p : ℤ) ∣ (bernoulli' (p - k)).num := by
    by_contra hn
    exact h ⟨k, hk, hk3, hn, hkb⟩
  have hd : f.natDegree = 2 * r + 3 := by
    rw [reducedPolynomial_degree]
    omega
  have ho : Odd (p - 2) := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨a - 1, by omega⟩
  -- Reflection transfers the zero of order at least r from zero to one.
  obtain ⟨q, hqd, hq⟩ := reversed_factor f r hd
    (reducedPolynomial_reflection p (p - 2) (by omega) ho)
    (low_coefficients_vanish p r hp hp17 hr hv)
  obtain ⟨a0, a1, a2, a3, a4⟩ := top_coefficients p hp17
  have hzero := cubic_contradiction p r hp17 hr f.reverse q hqd hq a0 a1 a2 a3 a4
  have hdvd : p ∣ 161 := (ZMod.natCast_eq_zero_iff _ p).mp hzero
  have hpr : p ∣ 7 ∨ p ∣ 23 := hp.dvd_mul.mp (by norm_num only [Nat.reduceMul]; exact hdvd)
  rcases hpr with h7 | h23
  · have := Nat.le_of_dvd (by decide : 0 < 7) h7
    omega
  · have := (Nat.dvd_prime (by decide : Nat.Prime 23)).mp h23
    rcases this with h1 | h23
    · omega
    · exact he h23

end

end MetaMathlibExt
