/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.SpecialFunctions.QPochhammer
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKF3DivF1CubeTwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanEntry30
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProduct

/-!
# Four 2-dissections of quotients of Euler products

The 2-dissections of `f₃ / f₁`, `f₁³ / f₃`, `f₅ / f₁` and `f₁ / f₅`, with denominators cleared.
The proof is derived here.

For `f₃ / f₁`, the Jacobi triple product gives `f(q, q⁵) = f₂² f₃ f₁₂ / (f₁ f₄ f₆)`, and
Ramanujan's Entry 30 splits `f(q, q⁵) = f(q⁸, q¹⁶) + q f(q⁴, q²⁰)`. For `f₅ / f₁`, the triple
product gives `f(q, q⁹) f(q³, q⁷) = f₂² f₅ f₂₀ / (f₁ f₄)`, and Ramanujan's Entry 29 splits this
product into `f(q⁸, q¹²) f(q⁴, q¹⁶) + q f(q², q¹⁸) f(q⁶, q¹⁴)`. Each identity on the punctured
open unit disk moves to integer power series through `q`-expansions. Replacing `q` by `-q` then
turns the 2-dissection of `f₃ / f₁³` into that of `f₁³ / f₃`, and that of `f₅ / f₁` into that of
`f₁ / f₅`.

## References

* Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic Partitions
  with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Lemma 3, eqs. (9), (10), (13),
  (14), the source of the statement.
* The proof uses `ramanujanThetaRaw_eq_qPochhammerInfRaw`, `ramanujanTheta_entry30`,
  `ramanujanTheta_mul_of_mul_eq`, `qPochhammerInfRaw_split`, the transfer lemmas of
  `one_div_f1_pow_four_eight_twelve_two_dissection`, `f3_div_f1_cube_two_dissection` and
  `rescale_neg_one_qEulerProduct_identity`. The nonvanishing of q-Pochhammer products is adapted
  from `pochhammer_ne_zero` in
  `MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2SqDivF1Dissection`, the
  pairing of `(a; r)_∞` with `(-a; r)_∞` from `pair_prod` in
  `MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi`, and the substitution of
  `-q` from `one_div_f1_f3_two_dissection` in
  `MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct`.
-/

open PowerSeries

namespace MetaMathlibExt

open QPochhammer
open f1_mul_f3_two_dissection (norm_pow_lt_one)

namespace f3_f5_quotients_two_dissection

local notation "P" => qPochhammerInfRaw

local notation "θ" => ramanujanThetaRaw

/-! ### q-Pochhammer products on the open unit disk -/

private lemma pochhammer_ne_zero {a r : ℂ} (ha : ‖a‖ < 1) (hr : ‖r‖ < 1) : P a r ≠ 0 := by
  rw [qPochhammerInfRaw_eq_tprod]
  simp_rw [sub_eq_add_neg]
  apply tprod_one_add_ne_zero_of_summable
  · intro n hn
    have he : a * r ^ n = 1 := by
      have he : 1 - a * r ^ n = 0 := by
        simpa only [← sub_eq_add_neg] using hn
      exact (sub_eq_zero.mp he).symm
    have hb : ‖a * r ^ n‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg a)
        (pow_le_one₀ (norm_nonneg r) hr.le)) ha
    simp [he] at hb
  · simpa only [norm_neg, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg r) hr).mul_left ‖a‖

/-- `(-a; r)_∞ = (a²; r²)_∞ / (a; r)_∞`. -/
private lemma pochhammer_neg {a r : ℂ} (ha : ‖a‖ < 1) (hr : ‖r‖ < 1) :
    P (-a) r = P (a ^ 2) (r ^ 2) / P a r := by
  rw [eq_div_iff (pochhammer_ne_zero ha hr)]
  have hp := (hasProd_qPochhammerInf (-a) r hr).mul (hasProd_qPochhammerInf a r hr)
  apply hp.unique
  exact (hasProd_qPochhammerInf (a ^ 2) (r ^ 2) (norm_pow_lt_one hr two_ne_zero)).congr_fun
    fun n => by ring

private lemma pochhammer_split (a : ℂ) {r : ℂ} (hr : ‖r‖ < 1) (d : ℕ) [NeZero d] :
    P a r = ∏ i : Fin d, P (a * r ^ i.val) (r ^ d) :=
  qPochhammerInfRaw_split a r hr d

/-! ### Theta products as Euler quotients -/

/-- `f(q, q⁵) f₁ f₄ f₆ = f₂² f₃ f₁₂`. -/
private lemma theta_one_five {q : ℂ} (hq : ‖q‖ < 1) :
    θ q (q ^ 5) * (P q q * P (q ^ 4) (q ^ 4) * P (q ^ 6) (q ^ 6)) =
      P (q ^ 2) (q ^ 2) ^ 2 * P (q ^ 3) (q ^ 3) * P (q ^ 12) (q ^ 12) := by
  have h6 : q * q ^ 5 = q ^ 6 := by ring
  have hq6 := norm_pow_lt_one hq (n := 6) (by norm_num)
  have hq12 := norm_pow_lt_one hq (n := 12) (by norm_num)
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (by rw [h6]; exact hq6), h6, pochhammer_neg hq hq6,
    pochhammer_neg (norm_pow_lt_one hq (n := 5) (by norm_num)) hq6, pochhammer_split q hq 12,
    pochhammer_split (q ^ 2) (norm_pow_lt_one hq (n := 2) (by norm_num)) 6,
    pochhammer_split (q ^ 3) (norm_pow_lt_one hq (n := 3) (by norm_num)) 4,
    pochhammer_split (q ^ 4) (norm_pow_lt_one hq (n := 4) (by norm_num)) 3,
    pochhammer_split (q ^ 6) hq6 2, pochhammer_split q hq6 2, pochhammer_split (q ^ 5) hq6 2]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ]
  ring_nf
  have hB (r : ℕ) (hr : r ≠ 0) : P (q ^ r) (q ^ 12) ≠ 0 :=
    pochhammer_ne_zero (norm_pow_lt_one hq hr) hq12
  field_simp [pochhammer_ne_zero hq hq12, hB 2 (by norm_num), hB 3 (by norm_num),
    hB 4 (by norm_num), hB 5 (by norm_num), hB 6 (by norm_num), hB 7 (by norm_num),
    hB 8 (by norm_num), hB 9 (by norm_num), hB 10 (by norm_num), hB 11 (by norm_num),
    hB 12 (by norm_num)]

/-- `f(q, q²) f₁ f₆ = f₂ f₃²`. -/
private lemma theta_one_two {q : ℂ} (hq : ‖q‖ < 1) :
    θ q (q ^ 2) * (P q q * P (q ^ 6) (q ^ 6)) = P (q ^ 2) (q ^ 2) * P (q ^ 3) (q ^ 3) ^ 2 := by
  have h3 : q * q ^ 2 = q ^ 3 := by ring
  have hq3 := norm_pow_lt_one hq (n := 3) (by norm_num)
  have hq6 := norm_pow_lt_one hq (n := 6) (by norm_num)
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (by rw [h3]; exact hq3), h3,
    pochhammer_neg hq hq3, pochhammer_neg (norm_pow_lt_one hq (n := 2) (by norm_num)) hq3,
    pochhammer_split q hq 6, pochhammer_split (q ^ 2) (norm_pow_lt_one hq (n := 2) (by norm_num)) 3,
    pochhammer_split (q ^ 3) hq3 2, pochhammer_split q hq3 2,
    pochhammer_split (q ^ 2) hq3 2]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ]
  ring_nf
  have hB (r : ℕ) (hr : r ≠ 0) : P (q ^ r) (q ^ 6) ≠ 0 :=
    pochhammer_ne_zero (norm_pow_lt_one hq hr) hq6
  field_simp [pochhammer_ne_zero hq hq6, hB 2 (by norm_num), hB 3 (by norm_num),
    hB 4 (by norm_num), hB 5 (by norm_num), hB 6 (by norm_num)]

/-- `f(q, q⁴) f(q², q³) f₁ f₁₀ = f₂ f₅³`. -/
private lemma theta_pair_five {q : ℂ} (hq : ‖q‖ < 1) :
    θ q (q ^ 4) * θ (q ^ 2) (q ^ 3) * (P q q * P (q ^ 10) (q ^ 10)) =
      P (q ^ 2) (q ^ 2) * P (q ^ 5) (q ^ 5) ^ 3 := by
  have h5 : q * q ^ 4 = q ^ 5 := by ring
  have h5' : q ^ 2 * q ^ 3 = q ^ 5 := by ring
  have hq5 := norm_pow_lt_one hq (n := 5) (by norm_num)
  have hq10 := norm_pow_lt_one hq (n := 10) (by norm_num)
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (a := q) (b := q ^ 4) (by rw [h5]; exact hq5),
    ramanujanThetaRaw_eq_qPochhammerInfRaw (a := q ^ 2) (b := q ^ 3) (by rw [h5']; exact hq5),
    h5, h5', pochhammer_neg hq hq5,
    pochhammer_neg (norm_pow_lt_one hq (n := 2) (by norm_num)) hq5,
    pochhammer_neg (norm_pow_lt_one hq (n := 3) (by norm_num)) hq5,
    pochhammer_neg (norm_pow_lt_one hq (n := 4) (by norm_num)) hq5, pochhammer_split q hq 10,
    pochhammer_split (q ^ 2) (norm_pow_lt_one hq (n := 2) (by norm_num)) 5,
    pochhammer_split (q ^ 5) hq5 2, pochhammer_split q hq5 2, pochhammer_split (q ^ 2) hq5 2,
    pochhammer_split (q ^ 3) hq5 2, pochhammer_split (q ^ 4) hq5 2]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ]
  ring_nf
  have hB (r : ℕ) (hr : r ≠ 0) : P (q ^ r) (q ^ 10) ≠ 0 :=
    pochhammer_ne_zero (norm_pow_lt_one hq hr) hq10
  field_simp [pochhammer_ne_zero hq hq10, hB 2 (by norm_num), hB 3 (by norm_num),
    hB 4 (by norm_num), hB 5 (by norm_num), hB 6 (by norm_num), hB 7 (by norm_num),
    hB 8 (by norm_num), hB 9 (by norm_num), hB 10 (by norm_num)]

/-- `f(q, q⁹) f(q³, q⁷) f₁ f₄ = f₂² f₅ f₂₀`. -/
private lemma theta_pair_ten {q : ℂ} (hq : ‖q‖ < 1) :
    θ q (q ^ 9) * θ (q ^ 3) (q ^ 7) * (P q q * P (q ^ 4) (q ^ 4)) =
      P (q ^ 2) (q ^ 2) ^ 2 * P (q ^ 5) (q ^ 5) * P (q ^ 20) (q ^ 20) := by
  have h10 : q * q ^ 9 = q ^ 10 := by ring
  have h10' : q ^ 3 * q ^ 7 = q ^ 10 := by ring
  have hq10 := norm_pow_lt_one hq (n := 10) (by norm_num)
  have hq20 := norm_pow_lt_one hq (n := 20) (by norm_num)
  rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (a := q) (b := q ^ 9) (by rw [h10]; exact hq10),
    ramanujanThetaRaw_eq_qPochhammerInfRaw (a := q ^ 3) (b := q ^ 7) (by rw [h10']; exact hq10),
    h10, h10', pochhammer_neg hq hq10,
    pochhammer_neg (norm_pow_lt_one hq (n := 9) (by norm_num)) hq10,
    pochhammer_neg (norm_pow_lt_one hq (n := 3) (by norm_num)) hq10,
    pochhammer_neg (norm_pow_lt_one hq (n := 7) (by norm_num)) hq10, pochhammer_split q hq 20,
    pochhammer_split (q ^ 2) (norm_pow_lt_one hq (n := 2) (by norm_num)) 10,
    pochhammer_split (q ^ 4) (norm_pow_lt_one hq (n := 4) (by norm_num)) 5,
    pochhammer_split (q ^ 5) (norm_pow_lt_one hq (n := 5) (by norm_num)) 4,
    pochhammer_split (q ^ 10) hq10 2, pochhammer_split q hq10 2, pochhammer_split (q ^ 9) hq10 2,
    pochhammer_split (q ^ 3) hq10 2, pochhammer_split (q ^ 7) hq10 2]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ]
  ring_nf
  have hB (r : ℕ) (hr : r ≠ 0) : P (q ^ r) (q ^ 20) ≠ 0 :=
    pochhammer_ne_zero (norm_pow_lt_one hq hr) hq20
  field_simp [pochhammer_ne_zero hq hq20, hB 2 (by norm_num), hB 3 (by norm_num),
    hB 4 (by norm_num), hB 5 (by norm_num), hB 6 (by norm_num), hB 7 (by norm_num),
    hB 8 (by norm_num), hB 9 (by norm_num), hB 10 (by norm_num), hB 11 (by norm_num),
    hB 12 (by norm_num), hB 13 (by norm_num), hB 14 (by norm_num), hB 15 (by norm_num),
    hB 16 (by norm_num), hB 17 (by norm_num), hB 18 (by norm_num), hB 19 (by norm_num),
    hB 20 (by norm_num)]

/-! ### The splittings of the theta functions -/

/-- Entry 30: `f(q, q⁵) = f(q⁸, q¹⁶) + q f(q⁴, q²⁰)`. -/
private lemma theta_one_five_split {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    θ q (q ^ 5) = θ (q ^ 8) (q ^ 16) + q * θ (q ^ 4) (q ^ 20) := by
  obtain ⟨-, hsum, hdiff⟩ := ramanujanTheta_entry30 q (q ^ 5)
    (by rw [show q * q ^ 5 = q ^ 6 by ring]; exact norm_pow_lt_one hq (by norm_num))
  specialize hdiff hq0
  rw [show q ^ 3 * q ^ 5 = q ^ 8 by ring, show q * (q ^ 5) ^ 3 = q ^ 16 by ring] at hsum
  rw [show q ^ 5 / q = q ^ 4 by rw [div_eq_iff hq0]; ring,
    show q ^ 5 * (q ^ 5) ^ 3 = q ^ 20 by ring] at hdiff
  linear_combination (1 / 2 : ℂ) * (hsum + hdiff)

/-- Entry 29: `f(q, q⁹) f(q³, q⁷) = f(q⁸, q¹²) f(q⁴, q¹⁶) + q f(q², q¹⁸) f(q⁶, q¹⁴)`. -/
private lemma theta_pair_ten_split {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    θ q (q ^ 9) * θ (q ^ 3) (q ^ 7) =
      θ (q ^ 8) (q ^ 12) * θ (q ^ 4) (q ^ 16) + q * θ (q ^ 2) (q ^ 18) * θ (q ^ 6) (q ^ 14) := by
  have h := ramanujanTheta_mul_of_mul_eq (a := q) (b := q ^ 9) (c := q ^ 3) (d := q ^ 7) hq0
    (by rw [show q * q ^ 9 = q ^ 10 by ring]; exact norm_pow_lt_one hq (by norm_num)) (by ring)
  rw [show q * q ^ 7 = q ^ 8 by ring, show q ^ 9 * q ^ 3 = q ^ 12 by ring,
    show q * q ^ 3 = q ^ 4 by ring, show q ^ 9 * q ^ 7 = q ^ 16 by ring,
    show q ^ 3 / q = q ^ 2 by rw [div_eq_iff hq0]; ring,
    show q ^ 2 * q ^ 9 * q ^ 7 = q ^ 18 by ring,
    show q ^ 7 / q = q ^ 6 by rw [div_eq_iff hq0]; ring,
    show q ^ 2 * q ^ 9 * q ^ 3 = q ^ 14 by ring] at h
  exact h

/-! ### The analytic identities -/

private lemma analytic_f3_div_f1 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    eulerFunction (q ^ 3) * eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 8) *
        eulerFunction (q ^ 12) * eulerFunction (q ^ 16) * eulerFunction (q ^ 24) *
        eulerFunction (q ^ 48) =
      eulerFunction q * (eulerFunction (q ^ 4) * eulerFunction (q ^ 6) *
          eulerFunction (q ^ 16) ^ 2 * eulerFunction (q ^ 24) ^ 3 +
        q * eulerFunction (q ^ 6) * eulerFunction (q ^ 8) ^ 3 * eulerFunction (q ^ 12) *
          eulerFunction (q ^ 48) ^ 2) := by
  have hT := theta_one_five_split hq0 hq
  have h1 := theta_one_five hq
  have hU := theta_one_two (norm_pow_lt_one hq (n := 8) (by norm_num))
  have hV := theta_one_five (norm_pow_lt_one hq (n := 4) (by norm_num))
  simp only [← pow_mul, Nat.reduceMul] at hU hV
  have he (k : ℕ) (hk : k ≠ 0) := qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one hq hk)
  rw [← qPochhammerInfRaw_eq_eulerFunction hq, ← he 2 (by norm_num), ← he 3 (by norm_num),
    ← he 4 (by norm_num), ← he 6 (by norm_num), ← he 8 (by norm_num), ← he 12 (by norm_num),
    ← he 16 (by norm_num), ← he 24 (by norm_num), ← he 48 (by norm_num)]
  linear_combination
    (-(P (q ^ 8) (q ^ 8) * P (q ^ 16) (q ^ 16) * P (q ^ 24) (q ^ 24) * P (q ^ 48) (q ^ 48))) * h1 +
    (P q q * P (q ^ 4) (q ^ 4) * P (q ^ 6) (q ^ 6) * P (q ^ 8) (q ^ 8) * P (q ^ 16) (q ^ 16) *
      P (q ^ 24) (q ^ 24) * P (q ^ 48) (q ^ 48)) * hT +
    (P q q * P (q ^ 4) (q ^ 4) * P (q ^ 6) (q ^ 6) * P (q ^ 16) (q ^ 16) *
      P (q ^ 24) (q ^ 24)) * hU +
    (q * P q q * P (q ^ 6) (q ^ 6) * P (q ^ 8) (q ^ 8) * P (q ^ 48) (q ^ 48)) * hV

private lemma analytic_f5_div_f1 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    eulerFunction (q ^ 5) * eulerFunction (q ^ 2) ^ 3 * eulerFunction (q ^ 8) *
        eulerFunction (q ^ 20) * eulerFunction (q ^ 40) =
      eulerFunction q * (eulerFunction (q ^ 2) * eulerFunction (q ^ 8) ^ 2 *
          eulerFunction (q ^ 20) ^ 3 +
        q * eulerFunction (q ^ 4) ^ 3 * eulerFunction (q ^ 10) * eulerFunction (q ^ 40) ^ 2) := by
  have hG := theta_pair_ten_split hq0 hq
  have h4 := theta_pair_ten hq
  have hH := theta_pair_five (norm_pow_lt_one hq (n := 4) (by norm_num))
  have hG2 := theta_pair_ten (norm_pow_lt_one hq (n := 2) (by norm_num))
  simp only [← pow_mul, Nat.reduceMul] at hH hG2
  have he (k : ℕ) (hk : k ≠ 0) := qPochhammerInfRaw_eq_eulerFunction (norm_pow_lt_one hq hk)
  rw [← qPochhammerInfRaw_eq_eulerFunction hq, ← he 2 (by norm_num), ← he 4 (by norm_num),
    ← he 5 (by norm_num), ← he 8 (by norm_num), ← he 10 (by norm_num), ← he 20 (by norm_num),
    ← he 40 (by norm_num)]
  linear_combination
    (-(P (q ^ 2) (q ^ 2) * P (q ^ 8) (q ^ 8) * P (q ^ 40) (q ^ 40))) * h4 +
    (P q q * P (q ^ 2) (q ^ 2) * P (q ^ 4) (q ^ 4) * P (q ^ 8) (q ^ 8) *
      P (q ^ 40) (q ^ 40)) * hG +
    (P q q * P (q ^ 2) (q ^ 2) * P (q ^ 8) (q ^ 8)) * hH +
    (q * P q q * P (q ^ 4) (q ^ 4) * P (q ^ 40) (q ^ 40)) * hG2

/-! ### Substituting `-q` -/

local notation "𝔣" => qEulerProduct

private lemma qEulerProduct_ne_zero {k : ℕ} (hk : 1 ≤ k) : 𝔣 k ≠ 0 := fun h => by
  simpa [h] using constantCoeff_qEulerProduct hk

private lemma rescale_expand_apply (a : ℤ) (k : ℕ) (hk : k ≠ 0) (F : ℤ⟦X⟧) :
    rescale a (expand k hk F) = expand k hk (rescale (a ^ k) F) := by
  ext n
  by_cases h : k ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_rescale, coeff_expand_mul, coeff_expand_mul, coeff_rescale, pow_mul]
  · rw [coeff_rescale, coeff_expand_of_not_dvd _ _ _ h, coeff_expand_of_not_dvd _ _ _ h, mul_zero]

private lemma rescale_even {k : ℕ} (hk : k ≠ 0) (he : Even k) : rescale (-1) (𝔣 k) = 𝔣 k := by
  rw [qEulerProduct_eq_expand k hk, rescale_expand_apply, he.neg_one_pow, rescale_one,
    RingHom.id_apply]

private lemma rescale_odd {k : ℕ} (ho : Odd k) :
    rescale (-1) (𝔣 k) * 𝔣 k * 𝔣 (4 * k) = 𝔣 (2 * k) ^ 3 := by
  have hk : k ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero ho)
  have h := congrArg (expand k hk) rescale_neg_one_qEulerProduct_identity
  rw [map_mul, map_mul, map_pow, ← ho.neg_one_pow, ← rescale_expand_apply,
    expand_qEulerProduct k 1 hk one_ne_zero, expand_qEulerProduct k 4 hk (by decide),
    expand_qEulerProduct k 2 hk two_ne_zero, mul_one] at h
  rwa [mul_comm k 4, mul_comm k 2] at h

end f3_f5_quotients_two_dissection

open f3_f5_quotients_two_dissection one_div_f1_pow_four_eight_twelve_two_dissection

@[expose] public section

local notation "𝔣" => qEulerProduct

/-- **Four 2-dissections of quotients of Euler products.** Write
$f_k = \prod_{m \ge 1} (1 - q^{km})$ for the Euler products in the ring of integer power series
in $q$. Then
$$
f_3 f_2^2 f_8 f_{12} f_{16} f_{24} f_{48} =
f_1 \left(f_4 f_6 f_{16}^2 f_{24}^3 + q f_6 f_8^3 f_{12} f_{48}^2\right),
$$
$$
f_1^3 f_4 f_6^2 f_{12} = f_3 \left(f_4^4 f_6^2 - 3 q f_2^2 f_{12}^4\right),
$$
$$
f_5 f_2^3 f_8 f_{20} f_{40} = f_1 \left(f_2 f_8^2 f_{20}^3 + q f_4^3 f_{10} f_{40}^2\right),
$$
$$
f_1 f_4 f_8 f_{10}^3 f_{40} = f_5 \left(f_2 f_8^2 f_{20}^3 - q f_4^3 f_{10} f_{40}^2\right).
$$

These are the 2-dissections of $f_3 / f_1$, $f_1^3 / f_3$, $f_5 / f_1$ and $f_1 / f_5$ with the
denominators cleared; for example, the first is
$f_3 / f_1 = \frac{f_4 f_6 f_{16} f_{24}^2}{f_2^2 f_8 f_{12} f_{48}} +
q \frac{f_6 f_8^2 f_{48}}{f_2^2 f_{16} f_{24}}$ multiplied by
$f_1 f_2^2 f_8 f_{12} f_{16} f_{24} f_{48}$.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Lemma 3, eqs. (9),
(10), (13), (14) (`integers-2024-A101-lem-3`). -/
public theorem f3_f5_quotients_two_dissection :
    𝔣 3 * 𝔣 2 ^ 2 * 𝔣 8 * 𝔣 12 * 𝔣 16 * 𝔣 24 * 𝔣 48 =
        𝔣 1 * (𝔣 4 * 𝔣 6 * 𝔣 16 ^ 2 * 𝔣 24 ^ 3 + X * 𝔣 6 * 𝔣 8 ^ 3 * 𝔣 12 * 𝔣 48 ^ 2) ∧
      𝔣 1 ^ 3 * 𝔣 4 * 𝔣 6 ^ 2 * 𝔣 12 =
        𝔣 3 * (𝔣 4 ^ 4 * 𝔣 6 ^ 2 - 3 * X * 𝔣 2 ^ 2 * 𝔣 12 ^ 4) ∧
      𝔣 5 * 𝔣 2 ^ 3 * 𝔣 8 * 𝔣 20 * 𝔣 40 =
        𝔣 1 * (𝔣 2 * 𝔣 8 ^ 2 * 𝔣 20 ^ 3 + X * 𝔣 4 ^ 3 * 𝔣 10 * 𝔣 40 ^ 2) ∧
      𝔣 1 * 𝔣 4 * 𝔣 8 * 𝔣 10 ^ 3 * 𝔣 40 =
        𝔣 5 * (𝔣 2 * 𝔣 8 ^ 2 * 𝔣 20 ^ 3 - X * 𝔣 4 ^ 3 * 𝔣 10 * 𝔣 40 ^ 2) := by
  have r (k : ℕ) (hk : k ≠ 0) := represents_euler k hk
  have r1 := r 1 one_ne_zero
  simp only [pow_one] at r1
  -- The 2-dissection of `f₃ / f₁`.
  have h9 : 𝔣 3 * 𝔣 2 ^ 2 * 𝔣 8 * 𝔣 12 * 𝔣 16 * 𝔣 24 * 𝔣 48 =
      𝔣 1 * (𝔣 4 * 𝔣 6 * 𝔣 16 ^ 2 * 𝔣 24 ^ 3 + X * 𝔣 6 * 𝔣 8 ^ 3 * 𝔣 12 * 𝔣 48 ^ 2) := by
    have hl := (((((r 3 (by decide)).mul ((r 2 two_ne_zero).pow 2)).mul (r 8 (by decide))).mul
      (r 12 (by decide))).mul (r 16 (by decide))).mul (r 24 (by decide)) |>.mul (r 48 (by decide))
    have hr := r1.mul (((((r 4 (by decide)).mul (r 6 (by decide))).mul
      ((r 16 (by decide)).pow 2)).mul ((r 24 (by decide)).pow 3)).add
      ((((represents_X.mul (r 6 (by decide))).mul ((r 8 (by decide)).pow 3)).mul
        (r 12 (by decide))).mul ((r 48 (by decide)).pow 2)))
    exact hl.eq_of_eval hr fun q hq0 hq => analytic_f3_div_f1 hq0 hq
  -- The 2-dissection of `f₅ / f₁`.
  have h13 : 𝔣 5 * 𝔣 2 ^ 3 * 𝔣 8 * 𝔣 20 * 𝔣 40 =
      𝔣 1 * (𝔣 2 * 𝔣 8 ^ 2 * 𝔣 20 ^ 3 + X * 𝔣 4 ^ 3 * 𝔣 10 * 𝔣 40 ^ 2) := by
    have hl := ((((r 5 (by decide)).mul ((r 2 two_ne_zero).pow 3)).mul (r 8 (by decide))).mul
      (r 20 (by decide))).mul (r 40 (by decide))
    have hr := r1.mul ((((r 2 two_ne_zero).mul ((r 8 (by decide)).pow 2)).mul
      ((r 20 (by decide)).pow 3)).add
      ((((represents_X.mul ((r 4 (by decide)).pow 3)).mul (r 10 (by decide))).mul
        ((r 40 (by decide)).pow 2))))
    exact hl.eq_of_eval hr fun q hq0 hq => analytic_f5_div_f1 hq0 hq
  have hr1 := rescale_odd (k := 1) odd_one
  have hr3 := rescale_odd (k := 3) (by decide)
  have hr5 := rescale_odd (k := 5) (by decide)
  simp only [Nat.reduceMul] at hr1 hr3 hr5
  refine ⟨h9, ?_, h13, ?_⟩
  · -- `q ↦ -q` in the 2-dissection of `f₃ / f₁³`.
    have hS := congrArg (rescale (-1 : ℤ)) f3_div_f1_cube_two_dissection
    simp only [map_mul, map_pow, map_add, map_ofNat, rescale_neg_one_X,
      rescale_even (k := 2) (by decide) (by decide), rescale_even (k := 4) (by decide) (by decide),
      rescale_even (k := 6) (by decide) (by decide),
      rescale_even (k := 12) (by decide) (by decide)] at hS
    have hc : 𝔣 2 ^ 9 * 𝔣 12 * 𝔣 4 ^ 2 * 𝔣 6 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (qEulerProduct_ne_zero (by decide)))
        (qEulerProduct_ne_zero (by decide))) (pow_ne_zero _ (qEulerProduct_ne_zero (by decide))))
        (qEulerProduct_ne_zero (by decide))
    apply mul_left_cancel₀ hc
    linear_combination (𝔣 3 * 𝔣 12 * 𝔣 1 ^ 3 * 𝔣 4 ^ 3) * hS -
      (𝔣 2 ^ 9 * 𝔣 12 ^ 2 * 𝔣 1 ^ 3 * 𝔣 4 ^ 3) * hr3 +
      (𝔣 3 * 𝔣 12 * (𝔣 4 ^ 6 * 𝔣 6 ^ 3 - 3 * X * 𝔣 2 ^ 2 * 𝔣 4 ^ 2 * 𝔣 6 * 𝔣 12 ^ 4) *
        ((rescale (-1) (𝔣 1) * 𝔣 1 * 𝔣 4) ^ 2 + rescale (-1) (𝔣 1) * 𝔣 1 * 𝔣 4 * 𝔣 2 ^ 3 +
          (𝔣 2 ^ 3) ^ 2)) * hr1
  · -- `q ↦ -q` in the 2-dissection of `f₅ / f₁`.
    have hS := congrArg (rescale (-1 : ℤ)) h13
    simp only [map_mul, map_pow, map_add, rescale_neg_one_X,
      rescale_even (k := 2) (by decide) (by decide), rescale_even (k := 4) (by decide) (by decide),
      rescale_even (k := 8) (by decide) (by decide), rescale_even (k := 10) (by decide) (by decide),
      rescale_even (k := 20) (by decide) (by decide),
      rescale_even (k := 40) (by decide) (by decide)] at hS
    have hc : 𝔣 2 ^ 3 * 𝔣 20 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (qEulerProduct_ne_zero (by decide)))
        (qEulerProduct_ne_zero (by decide))
    apply mul_left_cancel₀ hc
    linear_combination (𝔣 1 * 𝔣 4 * 𝔣 5 * 𝔣 20) * hS -
      (𝔣 1 * 𝔣 2 ^ 3 * 𝔣 4 * 𝔣 8 * 𝔣 20 * 𝔣 40) * hr5 +
      (𝔣 5 * 𝔣 20 * (𝔣 2 * 𝔣 8 ^ 2 * 𝔣 20 ^ 3 - X * 𝔣 4 ^ 3 * 𝔣 10 * 𝔣 40 ^ 2)) * hr1

end

end MetaMathlibExt
