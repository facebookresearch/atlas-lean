/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlined
import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlinedRegularCubicOverlinedCountThreeModEighteenTwelve
import MathlibExt.Combinatorics.Enumerative.Partition.RegularCubicOverlinedRegularCubicOverlinedCountThreePrimeModTwelve
import MathlibExt.Combinatorics.Enumerative.Partition.RegularPartitionsLKF9DivF1TwoDissection

/-!
# Prime congruences for nine-regular cubic partitions with odd parts overlined

Write $f_9/f_1=A(q^2)+qB(q^2)$. Squaring this identity isolates the odd part of the
partition series. After removing a factor of two and reducing modulo two, the same
dissection gives the progression $8n+5$. The prime-power step uses the shared descent
for diagonal forms from `RegularCubicOverlinedRegularCubicOverlinedCountThreePrimeModTwelve`,
here with $x^2+18y^2$.

## References

* [P. Buragohain and N. Saikia, *Some New Congruences for ℓ-Regular Cubic Partitions with
  Odd Parts Overlined* (Lemma 3, (15), and Theorem 13, (110)–(117))][buragohainSaikia2024].
-/

open PowerSeries

namespace MetaMathlibExt

local notation "𝔣" => qEulerProduct
local notation "𝒆" => expand 2 two_ne_zero

namespace RegularCubicOverlined

-- The odd part comes entirely from the cross term in (f₉/f₁)².
private lemma nine_odd_coeff (A B U : ℤ⟦X⟧) (h9 : 𝔣 9 = 𝔣 1 * (𝒆 A + X * 𝒆 B))
    (hU : 𝔣 1 * 𝔣 18 = 𝔣 2 * 𝔣 9 * U) (m : ℕ) :
    regularCubicOverlinedCount 9 (2 * m + 1) = 2 * coeff m (U * A * B) := by
  have hg : mk (regularCubicOverlinedCount 9) = 𝒆 U * (𝒆 A + X * 𝒆 B) ^ 2 := by
    apply (((qEulerProduct_isUnit 1 one_pos).pow 2).mul (qEulerProduct_isUnit 4 (by decide))
      |>.mul (qEulerProduct_isUnit 18 (by decide))).mul_left_cancel
    have hu : 𝔣 2 * 𝔣 36 = 𝔣 4 * 𝔣 18 * 𝒆 U := by
      simpa (disch := decide) only [map_mul, expand_qEulerProduct] using congrArg 𝒆 hU
    rw [regularCubicOverlinedCount_generatingFunction (l := 9) (by decide), h9]
    linear_combination (𝔣 1 * (𝒆 A + X * 𝒆 B)) ^ 2 * hu
  have hs : 𝒆 U * (𝒆 A + X * 𝒆 B) ^ 2 =
      𝒆 (U * (A ^ 2 + X * B ^ 2)) + 2 * (X * 𝒆 (U * A * B)) := by
    simp only [map_mul, map_add, map_pow, expand_X]
    ring
  have h := congrArg (coeff (2 * m + 1)) (hg.trans hs)
  rwa [coeff_mk, map_add, coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega), zero_add,
    coeff_ofNat_mul, coeff_succ_X_mul, coeff_expand_mul] at h

private lemma nine_base_mod_four (n : ℕ) : regularCubicOverlinedCount 9 (8 * n + 5) ≡
    2 * coeff n (𝔣 1 * 𝔣 18) [ZMOD 4] := by
  -- Use one common denominator D for both halves of the dissection.
  let D := 𝔣 1 ^ 3 * 𝔣 3 * 𝔣 6 * 𝔣 18
  have hD : IsUnit D := by
    simp (disch := decide) [D, isUnit_iff_constantCoeff, constantCoeff_qEulerProduct]
  obtain ⟨A, hA⟩ : D ∣ 𝔣 1 * 𝔣 6 ^ 4 * 𝔣 9 := hD.dvd
  obtain ⟨B, hB⟩ : D ∣ 𝔣 2 ^ 2 * 𝔣 3 ^ 2 * 𝔣 18 ^ 2 := hD.dvd
  obtain ⟨U, hU⟩ : 𝔣 2 * 𝔣 9 ∣ 𝔣 1 * 𝔣 18 :=
    ((qEulerProduct_isUnit 2 (by decide)).mul (qEulerProduct_isUnit 9 (by decide))).dvd
  let T := 𝒆 A + X * 𝒆 B
  have h9 : 𝔣 9 = 𝔣 1 * T := by
    apply (hD.map 𝒆).mul_left_cancel
    calc
      _ = 𝔣 1 * (𝒆 (D * A) + X * 𝒆 (D * B)) := by
        rw [← hA, ← hB]
        simp (disch := decide) only [D, map_mul, map_pow, expand_qEulerProduct]
        linear_combination f9_div_f1_two_dissection
      _ = _ := by simp only [T, map_mul]; ring
  have r2 := map_qEulerProduct_double_zmod_two 1 (by decide)
  have r6 := map_qEulerProduct_double_zmod_two 3 (by decide)
  have r12 := map_qEulerProduct_double_zmod_two 6 (by decide)
  norm_num1 at r2 r6 r12
  -- Modulo two the odd coefficients, divided by two, generate f₁₂ f₁₈ / f₂.
  have hr : red2 (U * A * B) = red2 (𝒆 (𝔣 6 * T)) := by
    apply (euler_isUnit (ZMod 2) 2 (by decide)).mul_left_cancel
    have ht : 𝔣 2 * 𝒆 (𝔣 6 * T) = 𝔣 12 * 𝔣 18 := by
      have ht' : 𝔣 1 * (𝔣 6 * T) = 𝔣 6 * 𝔣 9 := by rw [h9]; ring
      simpa (disch := decide) only [map_mul, expand_qEulerProduct] using congrArg 𝒆 ht'
    rw [← map_mul, ← map_mul, ht]
    apply (((hD.pow 2).mul (qEulerProduct_isUnit 9 (by decide))).map red2).mul_left_cancel
    have he : D ^ 2 * 𝔣 9 * (𝔣 2 * (U * A * B)) =
        (𝔣 1 * 𝔣 18) * (𝔣 1 * 𝔣 6 ^ 4 * 𝔣 9) * (𝔣 2 ^ 2 * 𝔣 3 ^ 2 * 𝔣 18 ^ 2) := by
      rw [hU, hA, hB]
      ring
    rw [← map_mul, ← map_mul, he]
    simp only [red2, D, map_mul, map_pow, r2, r12, r6]
    ring
  -- Reuse the odd half B of the same dissection in f₆ T.
  have hb : red2 (𝔣 3 * B) = red2 (𝔣 1 * 𝔣 18) := by
    apply (hD.map red2).mul_left_cancel
    rw [← map_mul, ← map_mul, mul_left_comm D (𝔣 3), ← hB]
    simp only [red2, D, map_mul, map_pow, r2, r6]
    ring
  have hcoeff : coeff (2 * (2 * n + 1)) (red2 (U * A * B)) =
      coeff n (red2 (𝔣 1 * 𝔣 18)) := by
    have ht : 𝔣 6 * T = 𝒆 (𝔣 3 * A) + X * 𝒆 (𝔣 3 * B) := by
      simp only [T, map_mul, expand_qEulerProduct 2 3 two_ne_zero (by decide)]
      ring
    rw [hr, map_expand, coeff_expand_mul, ht, map_add, map_mul red2 X,
      map_X, map_expand, map_expand, map_add, coeff_expand_of_not_dvd _ _ _ (by omega),
      zero_add, coeff_succ_X_mul, coeff_expand_mul, hb]
  rw [show 8 * n + 5 = 2 * (2 * (2 * n + 1)) + 1 by ring, nine_odd_coeff A B U h9 hU]
  simp only [red2, coeff_map, Int.coe_castRingHom] at hcoeff
  exact ((ZMod.intCast_eq_intCast_iff _ _ 2).mp hcoeff).mul_left' (c := 2)

end RegularCubicOverlined

/-- **Congruences modulo 4 for 9-regular cubic partitions with odd parts overlined.** Let
$a_9(n)$ be the number of $9$-regular cubic partitions of $n$ with odd parts overlined, and let
$f_k = \prod_{m \ge 1} (1 - q^{km})$. Let $p \ge 5$ be a prime with Legendre symbol
$\left(\frac{-2}{p}\right) = -1$, and let $\delta \ge 0$. Then for every $n \ge 0$,
$$a_9\left(8p^{2\delta} n + \frac{19p^{2\delta} - 4}{3}\right) \equiv 2c_n \pmod 4,$$
where $c_n$ is the coefficient of $q^n$ in $f_1 f_{18}$, and for all $n \ge 0$ and all $t$ with
$1 \le t \le p - 1$,
$$a_9\left(8p^{2\delta+2} n + 8p^{2\delta+1} t + \frac{19p^{2\delta+2} - 4}{3}\right)
\equiv 0 \pmod 4.$$
The divisions by $3$ are exact.

Source: Pujashree Buragohain and Nipen Saikia, *Some New Congruences for l-Regular Cubic
Partitions with Odd Parts Overlined*, INTEGERS 24 (2024), Article A101, Theorem 13, eq. (110)
and the unnumbered congruence after it (`integers-2024-A101-thm-13`). -/
public theorem regularCubicOverlinedCount_nine_prime_mod_four (p : ℕ) [Fact p.Prime]
    (hp : 5 ≤ p) (hleg : legendreSym p (-2) = -1) (δ : ℕ) :
    (∀ n : ℕ, regularCubicOverlinedCount 9 (8 * p ^ (2 * δ) * n + (19 * p ^ (2 * δ) - 4) / 3) ≡
        2 * coeff n (𝔣 1 * 𝔣 18) [ZMOD 4]) ∧
      ∀ n t : ℕ, 1 ≤ t → t ≤ p - 1 →
        regularCubicOverlinedCount 9 (8 * p ^ (2 * δ + 2) * n + 8 * p ^ (2 * δ + 1) * t +
          (19 * p ^ (2 * δ + 2) - 4) / 3) ≡ 0 [ZMOD 4] := by
  have h3 : ((3 : ℤ) : ZMod p) ≠ 0 := by
    norm_cast
    exact (ZMod.natCast_eq_zero_iff 3 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h : legendreSym p (-(1 * 18 : ℤ)) = -1 := by
    rw [show -(1 * 18 : ℤ) = -2 * 3 ^ 2 by norm_num, legendreSym.mul, hleg,
      legendreSym.sq_one' p h3, mul_one]
  exact RegularCubicOverlined.count_from_norm 1 18 (by decide) (by decide) p hp h
    (regularCubicOverlinedCount 9) 5 4 2 rfl RegularCubicOverlined.nine_base_mod_four δ

end MetaMathlibExt
