/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Size

/-! # Bit lengths of factor certificates for composite integers -/

@[expose] public section

namespace Nat

/-- **Binary width of a positive product.** For positive integers $a$ and $b$, let $s(x)$
count the digits in the base-two representation of $x$ without leading zeroes. The width
$s(ab)$ is at most $s(a)+s(b)$ and at least one less than that sum.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §6.3, Eq. (6.2) and its proof, pp. 206–207,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
For a composite input the source allows two extra bits for the sum of the separate binary
widths of its two proper factors. Both product-width bounds for arbitrary positive factors,
including the one-bit slack, are proved here. -/
theorem product_factor_width {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a*b).size ≤ a.size + b.size ∧ a.size + b.size ≤ (a*b).size + 1 := by
  constructor
  · apply size_le.mpr
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (lt_size_self a) (lt_size_self b)
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (size_pos.mpr ha))
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (size_pos.mpr hb))
    have hia : 2 ^ i ≤ a := lt_size.mp (hi ▸ Nat.lt_succ_self _)
    have hjb : 2 ^ j ≤ b := lt_size.mp (hj ▸ Nat.lt_succ_self _)
    have hprod : i + j < (a*b).size := lt_size.mpr (by
      rw [pow_add]; exact Nat.mul_le_mul hia hjb)
    omega

/-- **Checking a factor certificate.** For natural numbers $x,a,b$, the verifier accepts the
certificate $(a,b)$ exactly when both proposed factors are at least two and their product is
$x$. The two binary fields are supplied separately, not concatenated without a separator.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §6.3, Eq. (6.2) and its proof, pp. 206–207,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
For a composite input the source allows two extra bits for the sum of the separate binary
widths of its two proper factors. The executable product-and-lower-bound verifier is defined
here; the text also explicitly tests that each factor is smaller than the input. -/
def checkCompositeFactors (x a b : ℕ) : Bool := decide (2 ≤ a ∧ 2 ≤ b ∧ a * b = x)

/-- **Compositeness has a short binary certificate.** Let $x\ge2$ be an integer. It is
nonprime precisely when some factors $2\le a,b<x$ pass the product test and together use no
more than $s(x)+1$ bits, where $s$ counts digits of a positive binary numeral without padding.
The length is the sum of the two field widths; framing and separators are not counted.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §6.3, Eq. (6.2) and its proof, pp. 206–207,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
For a composite input the source allows two extra bits for the sum of the separate binary
widths of its two proper factors. The criterion with just one extra bit rather than two is
proved here. -/
theorem not_prime_iff_short_factor_certificate {x : ℕ} (hx : 2 ≤ x) : ¬ x.Prime ↔
    ∃ a b, a < x ∧ b < x ∧ checkCompositeFactors x a b = true ∧ a.size + b.size ≤ x.size + 1 := by
  constructor
  · intro h
    obtain ⟨a,b,ha,hb,hp⟩ := (not_prime_iff_exists_mul_eq hx).mp h
    have ha2 : 2 ≤ a := by
      by_contra! hl
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp_all
    have hb2 : 2 ≤ b := by
      by_contra! hl
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp_all
    exact ⟨a,b,ha,hb,by simp [checkCompositeFactors,ha2,hb2,hp],
      hp ▸ (product_factor_width (by omega : 0 < a) (by omega : 0 < b)).2⟩
  · rintro ⟨a,b,ha,_,ok,_⟩
    obtain ⟨ha2, _, hp⟩ := of_decide_eq_true ok
    exact not_prime_of_dvd_of_lt ⟨b,hp.symm⟩ ha2 ha

/-- **Two-bit slack for a compositeness witness.** For an integer $x\ge2$, nonprimality is
equivalent to the existence of natural factors $a,b$ strictly between one and $x$ whose product
is $x$ and whose two binary numerals have total length at most $s(x)+2$. Here $s(x)$ is the
number of bits in $x$ with no leading zeroes, and the two factors are separate fields.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §6.3, Eq. (6.2) and its proof, pp. 206–207,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
For a composite input the source allows two extra bits for the sum of the separate binary
widths of its two proper factors. The two-bit criterion is formalized here for $x\ge2$, with
two separate fields and no encoding overhead. -/
theorem not_prime_iff_two_bit_slack {x : ℕ} (hx : 2 ≤ x) : ¬ x.Prime ↔
    ∃ a b, a < x ∧ b < x ∧ checkCompositeFactors x a b = true ∧ a.size + b.size ≤ x.size + 2 := by
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, hc, hn⟩ := (not_prime_iff_short_factor_certificate hx).mp h
    exact ⟨a, b, ha, hb, hc, by omega⟩
  · rintro ⟨a, b, ha, _, ok, _⟩
    obtain ⟨ha2, _, hp⟩ := of_decide_eq_true ok
    exact not_prime_of_dvd_of_lt ⟨b, hp.symm⟩ ha2 ha

end Nat
