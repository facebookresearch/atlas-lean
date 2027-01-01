/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Diagonal quadratic rational supercongruence

For every prime p ≥ 5 and n, k ≥ 1, the OEIS A386548 coefficients satisfy
a(n·pᵏ) ≡ a(n·pᵏ⁻¹) (mod p^(2k)).

We prove `diagonal_quadratic_rational_supercongruence_holds` by extracting coefficients
from powers of the quotient (1 − X²) / (1 + X³).

Statement sources:

* OEIS A386548, https://oeis.org/A386548
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/386548_8788c4f8.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_A386548_supercongruence_conjecture.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/386548_8788c4f8.lean
-/

namespace MathlibExt.NumberTheory.OeisA386548Wanted

/-- Σ_{k=0}^{⌊n/2⌋} (−1)ᵏ·C(n+k−1,k)·C(n−k−1,n−2k). -/
def diagonalQuadraticRationalCoefficient (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (-1 : ℤ) ^ k *
    ((n + k - 1).choose k : ℤ) * ((n - k - 1).choose (n - 2 * k) : ℤ)

/-- OEIS A386548: for every prime p ≥ 5 and n, k ≥ 1, a(n·pᵏ) ≡ a(n·pᵏ⁻¹) (mod p^(2k)). -/
def diagonal_quadratic_rational_supercongruence : Prop :=
  ∀ p n k : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
    Int.ModEq (p ^ (2 * k)) (diagonalQuadraticRationalCoefficient (n * p ^ k))
      (diagonalQuadraticRationalCoefficient (n * p ^ (k - 1)))

section Helpers

open Finset PowerSeries

private def indices (p a : ℕ) := (Ioc 0 a).filter fun i => ¬ p ∣ i

private def block (p a b : ℕ) := ∏ i ∈ indices p a, (b + i)

private lemma interval_prod (a b : ℕ) :
    ∏ i ∈ Ioc 0 a, (b + i) = a.factorial * (b + a).choose a := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  symm
  refine prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro i hi
    rw [mem_Ioc] at hi
    exact ⟨i - 1, mem_range.mpr (by omega), by omega⟩
  · intros
    omega

private lemma split_prod {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    (p * a).factorial * (p * b + p * a).choose (p * a) =
      (p ^ a * a.factorial) * (b + a).choose a * block p (p * a) (p * b) := by
  rw [← interval_prod, ← prod_filter_mul_prod_filter_not (Ioc 0 (p * a)) (p ∣ ·),
    mul_assoc (p ^ a), ← interval_prod]
  congr 1
  have he : p ^ a * ∏ i ∈ Ioc 0 a, (b + i) = ∏ i ∈ Ioc 0 a, p * (b + i) := by
    rw [prod_mul_distrib, prod_const, Nat.card_Ioc, Nat.sub_zero]
  rw [he]
  symm
  refine prod_bij (fun i _ => p * i) ?_ ?_ ?_ ?_
  · simp [hp, Nat.mul_le_mul_left_iff hp]
  · exact fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hp h
  · intro i hi
    obtain ⟨hi, j, rfl⟩ := mem_filter.mp hi
    exact ⟨j, by simpa [hp, Nat.mul_le_mul_left_iff hp] using hi, rfl⟩
  · intros
    exact mul_add _ _ _

-- Reflection pairs the factors at i and a − i. Shifting both by b adds b(b + a).
private lemma reflected {p a : ℕ} (ha : p ∣ a) (b : ℕ) :
    block p a b ^ 2 ≡ block p a 0 ^ 2 [MOD b * (b + a)] := by
  have flip (i : ℕ) (hi : i ∈ indices p a) : a - i ∈ indices p a := by
    simp only [indices, mem_filter, mem_Ioc] at *
    have hlt : i < a := lt_of_le_of_ne hi.1.2 (by rintro rfl; exact hi.2 ha)
    refine ⟨⟨by omega, by omega⟩, fun h => hi.2 ?_⟩
    simpa [Nat.sub_sub_self hi.1.2] using Nat.dvd_sub ha h
  have rev (c : ℕ) : block p a c = ∏ i ∈ indices p a, (c + (a - i)) := by
    symm
    have inv (i : ℕ) (hi : i ∈ indices p a) : a - (a - i) = i :=
      Nat.sub_sub_self (mem_Ioc.mp (mem_filter.mp hi).1).2
    exact prod_bij (fun i _ => a - i) flip
      (fun i hi j hj h => by rw [← inv i hi, ← inv j hj, h])
      (fun i hi => ⟨_, flip i hi, inv i hi⟩) (fun _ _ => rfl)
  rw [sq, sq]
  -- Pair the reflected factors with the original ones.
  nth_rw 2 [rev b]
  nth_rw 2 [rev 0]
  unfold block
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply Nat.ModEq.prod
  intro i hi
  have h := (mem_Ioc.mp (mem_filter.mp hi).1).2
  conv_lhs => rw [show (b + i) * (b + (a - i)) =
      b * (b + a) + (0 + i) * (0 + (a - i)) by
    nth_rw 2 [← Nat.add_sub_of_le h]
    ring]
  exact Nat.add_modEq_left

-- The smaller binomial coefficient supplies the missing factor of b + a.
-- We can then cancel the sum of the two blocks since it is twice a unit modulo p.
private lemma choose_scale {p k : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (a b : ℕ) (hn : p ^ k ∣ p * (b + a)) :
    (p * b + p * a).choose (p * a) ≡ (b + a).choose a [MOD p ^ (2 * k)] := by
  let u := block p (p * a) 0
  let v := block p (p * a) (p * b)
  let c := (b + a).choose a
  have hf : (p * a).factorial = p ^ a * a.factorial * u := by
    simpa [u] using split_prod hp.pos a 0
  have he : (p * b + p * a).choose (p * a) * u = c * v := by
    have h := split_prod hp.pos a b
    rw [hf, mul_assoc, mul_comm u, mul_assoc (p ^ a * a.factorial) _ (block _ _ _)] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hp.pos _) (Nat.factorial_pos _)) h
  have hu : ¬p ∣ u := by
    simp only [u, block, zero_add, hp.prime.dvd_finsetProd_iff]
    exact fun ⟨_, hi, hd⟩ => (mem_filter.mp hi).2 hd
  have hv : v ≡ u [MOD p] := by
    apply Nat.ModEq.prod
    intro i _
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p b)).add_right i
  have hs : ¬p ∣ v + u := by
    rw [(hv.add_right u).dvd_iff (dvd_refl p), ← two_mul]
    exact hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hu
  have hd : b + a ∣ c * b := by
    cases b with
    | zero => simp
    | succ b =>
      change b + 1 + a ∣ (b + 1 + a).choose a * (b + 1)
      rw [show b + 1 + a = b + a + 1 by omega]
      rw [show b + 1 = b + a + 1 - a by omega]
      rw [← Nat.choose_mul_succ_eq]
      exact dvd_mul_left _ _
  have hm : p ^ (2 * k) ∣ c * (p * b * (p * b + p * a)) := by
    rw [two_mul, pow_add, ← mul_add, show c * (p * b * (p * (b + a))) =
      p * (c * b) * (p * (b + a)) by ring]
    exact mul_dvd_mul (hn.trans (mul_dvd_mul_left _ hd)) hn
  have h := ((reflected (dvd_mul_right p a) (p * b)).mul_left' c).of_dvd hm
  change c * v ^ 2 ≡ c * u ^ 2 [MOD p ^ (2 * k)] at h
  apply Nat.ModEq.cancel_right_of_coprime ((hp.coprime_iff_not_dvd.mpr hu).pow_left _).gcd_eq_one
  rw [he]
  apply Nat.ModEq.cancel_right_of_coprime ((hp.coprime_iff_not_dvd.mpr hs).pow_left _).gcd_eq_one
  convert h.add_right (c * u * v) using 1 <;> ring

private lemma binom {p k n : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hn : p ^ k ∣ p * n)
    (i : ℕ) : (p * n).choose (p * i) ≡ n.choose i [MOD p ^ (2 * k)] := by
  by_cases hi : i ≤ n
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_comm i b] at *
    rw [mul_add]
    exact choose_scale hp h5 i b hn
  · rw [Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hi) hp.pos),
      Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]

private lemma binom_dvd {p k n i : ℕ} (hp : p.Prime) (hn : p ^ k ∣ n)
    (hi : ¬ p ∣ i) : p ^ k ∣ n.choose i := by
  apply ((hp.coprime_iff_not_dvd.mpr hi).pow_left k).dvd_of_dvd_mul_right
  cases i with
  | zero => simp at hi
  | succ i =>
    cases n with
    | zero => simp
    | succ n =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hn _

private lemma plus_coeff (n i : ℕ) :
    coeff i ((1 + X : PowerSeries ℤ) ^ n) = n.choose i := by
  simpa using (Polynomial.coeff_coe (R := ℤ) ((1 + Polynomial.X) ^ n) i).trans
    (Polynomial.coeff_one_add_X_pow ℤ n i)

private lemma minus_coeff (n i : ℕ) :
    coeff i ((1 - X : PowerSeries ℤ) ^ n) = (-1 : ℤ) ^ i * n.choose i := by
  have h := coeff_rescale ((1 + X : PowerSeries ℤ) ^ n) (-1) i
  rw [map_pow, map_add, map_one, rescale_X, map_neg, map_one, neg_one_mul,
    ← sub_eq_add_neg, plus_coeff] at h
  exact h

-- Substitute −X²/(1 − X) in the negative binomial series to recover the signed sum.
private noncomputable def series (n : ℕ) : PowerSeries ℤ :=
  subst (-(X ^ 2) * (invOneSubPow ℤ 1).val) (invOneSubPow ℤ n).val

private lemma inv_mul (n : ℕ) :
    (1 - X) ^ n * (invOneSubPow ℤ n).val = 1 := by
  rw [← invOneSubPow_inv_eq_one_sub_pow]
  exact (invOneSubPow ℤ n).inv_val

private lemma series_eq (n : ℕ) :
    (1 + X ^ 3) ^ n * series n = (1 - X ^ 2) ^ n := by
  let y : PowerSeries ℤ := -(X ^ 2) * (invOneSubPow ℤ 1).val
  have hy : HasSubst y := .of_constantCoeff_zero' (by simp [y])
  have hs : (1 - y) ^ n * series n = 1 := by
    have h := congrArg (substAlgHom (R := ℤ) hy) (inv_mul n)
    rw [map_mul, map_pow, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at h
    exact h
  have h1 : (1 - X) * (invOneSubPow ℤ 1).val = 1 := by simpa using inv_mul 1
  have he : (1 - X ^ 2) * (1 - y) = 1 + X ^ 3 := by
    unfold y
    calc
      _ = (1 - X ^ 2) + X ^ 2 * (1 + X) * ((1 - X) * (invOneSubPow ℤ 1).val) := by ring
      _ = _ := by rw [h1]; ring
  rw [← he, mul_pow, mul_assoc, hs, mul_one]

private lemma inv_coeff (n i : ℕ) (hn : 0 < n) :
    coeff i (invOneSubPow ℤ n).val = (↑((n + i - 1).choose i) : ℤ) := by
  rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hn, coeff_mk,
    Nat.choose_symm_add, show n - 1 + i = n + i - 1 by omega]

private lemma inv_pow (k : ℕ) :
    (invOneSubPow ℤ 1).val ^ k = (invOneSubPow ℤ k).val := by
  induction k with
  | zero => simp [invOneSubPow_zero]
  | succ k ih => rw [pow_succ, ih, invOneSubPow_add, Units.val_mul]

private lemma diagonal (n : ℕ) (hn : 0 < n) :
    coeff n (series n) = diagonalQuadraticRationalCoefficient n := by
  let y : PowerSeries ℤ := -(X ^ 2) * (invOneSubPow ℤ 1).val
  have hy : HasSubst y := .of_constantCoeff_zero' (by simp [y])
  have hc (i : ℕ) : coeff n (y ^ i) = (-1 : ℤ) ^ i *
      (if 2 * i ≤ n then coeff (n - 2 * i) (invOneSubPow ℤ i).val else 0) := by
    have he : y = C (-1) * (X ^ 2 * (invOneSubPow ℤ 1).val) := by simp [y]
    rw [he, mul_pow, ← map_pow, coeff_C_mul, mul_pow, ← pow_mul, inv_pow, coeff_X_pow_mul']
  unfold series diagonalQuadraticRationalCoefficient
  rw [coeff_subst' hy, finsum_eq_sum_of_support_subset _ (s := range (n / 2 + 1))]
  · apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [hc, ite_eq_left (show 2 * i ≤ n by omega), inv_coeff n i hn, smul_eq_mul]
    by_cases h : i = 0
    · subst i
      simp [invOneSubPow_zero, coeff_one, hn.ne', Nat.choose_eq_zero_of_lt
        (show n - 1 < n by omega)]
    rw [inv_coeff i _ (by omega), show i + (n - 2 * i) - 1 = n - i - 1 by omega]
    ring
  · intro i hi
    apply mem_range.mpr
    by_contra! h
    apply hi
    dsimp only
    rw [hc, ite_eq_right (show ¬2 * i ≤ n by omega), mul_zero, smul_zero]

-- Only degrees divisible by p need the stronger congruence. In a convolution at
-- such a degree, two indices outside pℕ contribute a factor of p^k each.
private def precision (p k i : ℕ) := if p ∣ i then 2 * k else k

private def matchesAt (p k i : ℕ) (f g : PowerSeries ℤ) : Prop :=
  coeff i f ≡ coeff i g [ZMOD (p : ℤ) ^ precision p k i]

private lemma scale_series {p k n : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hn : p ^ k ∣ p * n) (f : ℕ → PowerSeries ℤ) (s : ℤ) (hs : s ^ p = s)
    (hf : ∀ m j, coeff j (f m) = s ^ j * (m.choose j : ℤ)) (i : ℕ) :
    matchesAt p k i (f (p * n)) (expand p hp.ne_zero (f n)) := by
  unfold matchesAt precision
  rw [hf]
  split_ifs with hi
  · obtain ⟨j, rfl⟩ := hi
    rw [coeff_expand_mul, hf, pow_mul s, hs]
    apply Int.ModEq.mul_left
    rw [← Nat.cast_pow, Int.natCast_modEq_iff]
    exact binom hp h5 hn j
  · rw [coeff_expand_of_not_dvd _ _ _ hi, Int.modEq_zero_iff_dvd, ← Nat.cast_pow]
    exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (binom_dvd hp hn hi)) _

private lemma stretch {p d k : ℕ} (hp : p.Prime) (hd : d ≠ 0) (hpd : ¬p ∣ d)
    (f g : PowerSeries ℤ) (h : ∀ i, matchesAt p k i f (expand p hp.ne_zero g)) (i : ℕ) :
    matchesAt p k i (expand d hd f) (expand p hp.ne_zero (expand d hd g)) := by
  have he : expand p hp.ne_zero (expand d hd g) = expand d hd (expand p hp.ne_zero g) := by
    rw [← expand_mul, ← expand_mul]
    simp only [mul_comm p d]
  unfold matchesAt
  rw [he]
  by_cases hi : d ∣ i
  · obtain ⟨j, rfl⟩ := hi
    rw [coeff_expand_mul, coeff_expand_mul]
    simpa only [matchesAt, precision, hp.dvd_mul, hpd, false_or] using h j
  · rw [coeff_expand_of_not_dvd _ _ _ hi, coeff_expand_of_not_dvd _ _ _ hi]

private lemma product_term {p k i j : ℕ} (hp : p ≠ 0) {a b c d : PowerSeries ℤ}
    (hi : matchesAt p k i a (expand p hp c)) (hj : matchesAt p k j b (expand p hp d)) :
    coeff i a * coeff j b ≡ coeff i (expand p hp c) * coeff j (expand p hp d)
      [ZMOD (p : ℤ) ^ precision p k (i + j)] := by
  unfold matchesAt precision at *
  by_cases h : p ∣ i + j
  · rw [ite_eq_left h]
    by_cases h₁ : p ∣ i
    · have h₂ := (Nat.dvd_add_iff_right h₁).mpr h
      rw [ite_eq_left h₁] at hi
      rw [ite_eq_left h₂] at hj
      exact hi.mul hj
    · have h₂ : ¬p ∣ j := fun hj => h₁ ((Nat.dvd_add_iff_left hj).mpr h)
      rw [ite_eq_right h₁, coeff_expand_of_not_dvd _ _ _ h₁, Int.modEq_zero_iff_dvd] at hi
      rw [ite_eq_right h₂, coeff_expand_of_not_dvd _ _ _ h₂, Int.modEq_zero_iff_dvd] at hj
      rw [coeff_expand_of_not_dvd _ _ _ h₁, zero_mul, Int.modEq_zero_iff_dvd, two_mul, pow_add]
      exact mul_dvd_mul hi hj
  · rw [ite_eq_right h]
    exact (hi.of_dvd (pow_dvd_pow _ (by split <;> omega))).mul
      (hj.of_dvd (pow_dvd_pow _ (by split <;> omega)))

-- Isolate the term with first index zero and induct on the remaining coefficients.
private lemma quotient {p k : ℕ} (hp : p ≠ 0) {a b c d : PowerSeries ℤ}
    (ha : coeff 0 a = 1) (hc : coeff 0 c = 1)
    (h : ∀ i, matchesAt p k i a (expand p hp c))
    (hm : ∀ i, matchesAt p k i (a * b) (expand p hp (c * d))) (n : ℕ) :
    matchesAt p k n b (expand p hp d) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := hm n
    unfold matchesAt at he
    have hx : (0, n) ∈ antidiagonal n := by simp
    rw [map_mul (expand p hp), coeff_mul, coeff_mul, ← add_sum_erase _ _ hx, ← add_sum_erase _ _ hx,
      ha, one_mul, coeff_zero_eq_constantCoeff, constantCoeff_expand,
      ← coeff_zero_eq_constantCoeff, hc, one_mul] at he
    refine Int.ModEq.add_right_cancel ?_ he
    apply Int.ModEq.sum
    rintro ⟨i, j⟩ hij
    obtain ⟨hne, hsum⟩ := mem_erase.mp hij
    have hs : i + j = n := mem_antidiagonal.mp hsum
    have hj : j < n := by
      by_contra! hle
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simpa only [hs] using product_term hp (h i) (ih j hj)

private lemma step {p k m : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hm : 0 < m)
    (hn : p ^ k ∣ p * m) :
    diagonalQuadraticRationalCoefficient (p * m) ≡ diagonalQuadraticRationalCoefficient m
      [ZMOD (p : ℤ) ^ (2 * k)] := by
  have h₃ := stretch hp (d := 3) (by decide)
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) _ _
    (scale_series hp h5 hn (fun n => (1 + X) ^ n) 1 (one_pow p)
      (by intro n i; rw [one_pow, one_mul]; exact plus_coeff n i))
  have h₂ := stretch hp (d := 2) (by decide)
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) _ _
    (scale_series hp h5 hn (fun n => (1 - X) ^ n) (-1)
      (hp.odd_of_ne_two (by omega)).neg_one_pow minus_coeff)
  simp only [map_pow, map_add, map_sub, map_one, expand_X] at h₂ h₃
  have h := quotient (k := k) (a := (1 + X ^ 3) ^ (p * m)) (c := (1 + X ^ 3) ^ m)
    (b := series (p * m)) (d := series m) hp.ne_zero
    (by simp [coeff_zero_eq_constantCoeff]) (by simp [coeff_zero_eq_constantCoeff])
    (by simpa only [map_pow, map_add, map_one, expand_X] using h₃)
    (by rw [series_eq, series_eq]; simpa only [map_pow, map_sub, map_one, expand_X] using h₂)
    (p * m)
  unfold matchesAt precision at h
  rw [ite_eq_left (dvd_mul_right p m), coeff_expand_mul, diagonal m hm,
    diagonal _ (Nat.mul_pos hp.pos hm)] at h
  exact h

end Helpers

/-- OEIS A386548: for every prime p ≥ 5 and n, k ≥ 1, a(n·pᵏ) ≡ a(n·pᵏ⁻¹) (mod p^(2k)).

Moved from `OpenConjectures/NumberTheory/OeisA386548`. -/
public theorem diagonal_quadratic_rational_supercongruence_holds :
    diagonal_quadratic_rational_supercongruence := by
  intro p n k hp h5 hn hk
  obtain _ | k := k
  · omega
  rw [Nat.add_sub_cancel, pow_succ p k, show n * (p ^ k * p) = p * (n * p ^ k) by ring]
  apply step hp h5 (Nat.mul_pos hn (pow_pos hp.pos _))
  rw [show p * (n * p ^ k) = n * p ^ (k + 1) by ring]
  exact dvd_mul_left _ _

end MathlibExt.NumberTheory.OeisA386548Wanted
