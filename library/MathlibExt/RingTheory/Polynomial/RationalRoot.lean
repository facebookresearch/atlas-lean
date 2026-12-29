/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.RationalRoot
import MathlibExt.Data.Int.GCD

/-!
# Rational roots of integer polynomials
-/

namespace Polynomial

open IsFractionRing

/-- **Rational root theorem.** Let $f \in \mathbb{Z}[X]$ have no nonzero coefficients above
index $m$. If $r = c/d$ is a rational root of $f$, with integers $c,d$ satisfying $d \ne 0$ and
$\gcd(c,d) = 1$, then $c$ divides the constant coefficient and $d$ divides the coefficient of
$X^m$.

Source: [J. S. Milne, *Fields and Galois Theory* (Chapter 1, Factoring polynomials,
Proposition 1.11, p. 11)][milne2022fields] (not read; unverified). -/
public theorem dvd_coeffs_of_rational_root {f : Polynomial ℤ} {m : ℕ} {r : ℚ} {c d : ℤ}
    (hm : f.natDegree ≤ m) (hd : d ≠ 0) (hcd : Int.gcd c d = 1)
    (hr : r = (c : ℚ) / (d : ℚ)) (hroot : aeval r f = 0) :
    c ∣ f.coeff 0 ∧ d ∣ f.coeff m := by
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hdenQ : ((den ℤ r : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.coe_ne_zero (den ℤ r)
  have hcross : num ℤ r * d = c * den ℤ r := by
    have hfrac : ((num ℤ r : ℤ) : ℚ) / ((den ℤ r : ℤ) : ℚ) = (c : ℚ) / (d : ℚ) :=
      (mk'_num_den' ℤ r).trans hr
    exact_mod_cast (div_eq_div_iff hdenQ hdQ).mp hfrac
  have hcDvd : c ∣ num ℤ r := by
    have h : c ∣ d * num ℤ r := by
      rw [mul_comm, hcross]
      exact dvd_mul_right _ _
    simpa only [hcd, Nat.cast_one, Int.ediv_one] using
      (MetaMathlibExt.int_dvd_mul_iff_div_gcd_dvd c d _ (.inr hd)).mp h
  have hdDvd : d ∣ (den ℤ r : ℤ) := by
    have h : d ∣ c * (den ℤ r : ℤ) := by
      rw [← hcross]
      exact dvd_mul_left _ _
    simpa only [Int.gcd_comm d c, hcd, Nat.cast_one, Int.ediv_one] using
      (MetaMathlibExt.int_dvd_mul_iff_div_gcd_dvd d c _ (.inl hd)).mp h
  refine ⟨hcDvd.trans (num_dvd_of_is_root hroot), ?_⟩
  obtain hlt | heq := lt_or_eq_of_le hm
  · rw [coeff_eq_zero_of_natDegree_lt hlt]
    exact dvd_zero _
  · rw [← heq, coeff_natDegree]
    exact hdDvd.trans (den_dvd_of_is_root hroot)

end Polynomial
