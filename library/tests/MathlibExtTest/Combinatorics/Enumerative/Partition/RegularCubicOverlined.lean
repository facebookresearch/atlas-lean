/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlined

open MetaMathlibExt PowerSeries

namespace MetaMathlibExt.regularCubicOverlinedCount_four_prime_mod_four

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem five_nonsquare : legendreSym 5 (-2) = -1 := by
  apply (legendreSym.eq_neg_one_iff 5).mpr
  change ¬ ∃ x : ZMod 5, (-2 : ZMod 5) = x * x
  decide

-- Multiplication by the mth Euler factor subtracts the coefficient shifted by k * m.
private def eulerCoeff (k : ℕ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | m + 1, n => eulerCoeff k m n -
      if k * (m + 1) ≤ n then eulerCoeff k m (n - k * (m + 1)) else 0

private theorem coeff_euler (k : ℕ) (hk : 0 < k) (n : ℕ) :
    coeff n (qEulerProduct k) = eulerCoeff k n n := by
  let f (m : ℕ) := (1 : ℤ⟦X⟧) - X ^ (k * (m + 1))
  have partialCoeff (m j : ℕ) : coeff j (∏ i ∈ Finset.range m, f i) = eulerCoeff k m j := by
    induction m generalizing j with
    | zero => simp [eulerCoeff, coeff_one]
    | succ m ih =>
      simp only [Finset.prod_range_succ, f, mul_sub, mul_one, map_sub, coeff_mul_X_pow', ih,
        eulerCoeff]
  have stable (m : ℕ) (hm : n ≤ m) : eulerCoeff k m n = eulerCoeff k n n := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => simp [eulerCoeff, show ¬ k * (m + 1) ≤ n by nlinarith, ih]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_finset_range.eventually
    (coeff_prod_one_sub_X_pow_eventually_eq ℤ (n / k)))
  let m := max n M
  have hcoeff := hM m (le_max_right _ _)
  have heq : coeff n (expand k hk.ne' (∏ i ∈ Finset.range m, (1 - X ^ (i + 1) : ℤ⟦X⟧))) =
      coeff n (qEulerProduct k) := by
    rw [qEulerProduct_eq_expand k hk.ne']
    simp only [coeff_expand, hcoeff]
  have hprod : coeff n (∏ i ∈ Finset.range m, f i) = coeff n (qEulerProduct k) := by
    simpa only [map_prod, map_sub, map_one, map_pow, expand_X, ← pow_mul, f] using heq
  rw [← hprod, partialCoeff, stable m (le_max_left _ _)]

-- Multiplying a candidate by the unit denominator checks a finite prefix at once.
private theorem count_eq_of_coeff_euler_quotient (l d : ℕ) (hl : 1 ≤ l) (a : ℕ → ℤ)
    (h : ∀ i : Fin (d + 1), coeff i.val
      (qEulerProduct 2 * qEulerProduct l ^ 2 * qEulerProduct (4 * l) -
        qEulerProduct 1 ^ 2 * qEulerProduct 4 * qEulerProduct (2 * l) * mk a) = 0) :
    regularCubicOverlinedCount l d = a d := by
  let D := qEulerProduct 1 ^ 2 * qEulerProduct 4 * qEulerProduct (2 * l)
  have hD : IsUnit D := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [D, constantCoeff_qEulerProduct (by omega : 1 ≤ 2 * l),
      constantCoeff_qEulerProduct (by decide : 1 ≤ 4), constantCoeff_qEulerProduct le_rfl]
  have hg := regularCubicOverlinedCount_generatingFunction hl
  change D * mk (regularCubicOverlinedCount l) = _ at hg
  have hd : X ^ (d + 1) ∣ mk (regularCubicOverlinedCount l) - mk a := by
    apply hD.dvd_mul_left.mp
    rw [mul_sub, hg, X_pow_dvd_iff]
    exact fun n hn => h ⟨n, hn⟩
  have he := X_pow_dvd_iff.mp hd d (Nat.lt_succ_self d)
  simpa only [map_sub, coeff_mk, sub_eq_zero] using he

-- Through degree nine the extra factor f₁₆/f₈ contributes 1 + q⁸.
example : regularCubicOverlinedCount 4 9 = 130 := by
  let a (n : ℕ) : ℤ := [1, 2, 4, 8, 13, 22, 36, 56, 86, 130][n]?.getD 0
  calc
    _ = a 9 := by
      apply count_eq_of_coeff_euler_quotient 4 9 (by decide)
      simp (disch := decide) only [Nat.reduceMul, pow_two, map_sub, coeff_mul, coeff_mk,
        coeff_euler]
      decide
    _ = 130 := rfl

-- In degree at most three, the quotient at ℓ = 9 reduces to f₂/f₁².
-- The terms of f₁ are 1 - q - q² and those of f₂ are 1 - q² in this range.
example : regularCubicOverlinedCount 9 3 = 8 := by
  let a (n : ℕ) : ℤ := [1, 2, 4, 8][n]?.getD 0
  calc
    _ = a 3 := by
      apply count_eq_of_coeff_euler_quotient 9 3 (by decide)
      simp (disch := decide) only [Nat.reduceMul, pow_two, map_sub, coeff_mul, coeff_mk,
        coeff_euler]
      decide
    _ = 8 := rfl

-- The first forbidden part is 9. At degree 11 the unrestricted prefix loses the
-- contributions of one part 9, with or without an overline, and a partition of 2.
example : regularCubicOverlinedCount 9 11 = 416 := by
  let a (n : ℕ) : ℤ := [1, 2, 4, 8, 15, 26, 44, 72, 116, 180, 276, 416][n]?.getD 0
  calc
    _ = a 11 := by
      apply count_eq_of_coeff_euler_quotient 9 11 (by decide)
      simp (disch := decide) only [Nat.reduceMul, pow_two, map_sub, coeff_mul, coeff_mk,
        coeff_euler]
      decide
    _ = 416 := rfl

example : (8 : ℤ) ∣ regularCubicOverlinedCount 9 11 :=
  regularCubicOverlinedCount_nine_four_mul_add_three 2

-- One prime-square step takes the constant coefficient to index 37.
example : regularCubicOverlinedCount 4 37 ≡ 2 [ZMOD 4] := by
  have h := (regularCubicOverlinedCount_four_prime_mod_four 5 (by decide) five_nonsquare 1).1 0
  simpa (disch := decide) [coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct] using h

-- The first and last admissible nonzero residue classes at p = 5.
example : regularCubicOverlinedCount 4 57 ≡ 0 [ZMOD 4] ∧
    regularCubicOverlinedCount 4 117 ≡ 0 [ZMOD 4] := by
  have h := (regularCubicOverlinedCount_four_prime_mod_four 5 (by decide) five_nonsquare 0).2
  exact ⟨h 0 1 (by decide) (by decide), h 0 4 (by decide) (by decide)⟩

end MetaMathlibExt.regularCubicOverlinedCount_four_prime_mod_four
