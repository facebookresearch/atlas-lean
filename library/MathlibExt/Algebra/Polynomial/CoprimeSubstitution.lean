/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Content

/-!
# Coprimality under polynomial substitution
-/

public section

namespace Polynomial

/-- Over a field `K`, if `a` and `b` have monic gcd `1`, then `a.comp h` and `b.comp h`
also have monic gcd `1` for every nonconstant polynomial `h`. Either input may be zero,
but not both. The common composite setting calls for nonconstant `h`, although the proof
does not need this hypothesis. Decidable equality on `K` supplies the normalization used
by `gcd`.

Source: [Robert M. Beals, Joseph L. Wetherell and Michael E. Zieve,
*Polynomials with a common composite*, *Israel Journal of Mathematics* **174** (2009), 93–117
(first proof of Theorem 3.1, §3, p. 4 of arXiv:0707.1552v2, the coprimality assertion for the
substituted numerators and denominators and its use for the reduced fraction in the second
paragraph)][beals2009polynomials]. -/
lemma gcd_comp_eq_one {K : Type*} [Field K] [DecidableEq K] {a b h : K[X]}
    (_hh : 0 < h.natDegree) (hab : gcd a b = 1) : gcd (a.comp h) (b.comp h) = 1 := by
  obtain ⟨s, t, hst⟩ := exists_gcd_eq_mul_add_mul a b
  have hc : IsCoprime a b := ⟨s, t, by rw [mul_comm s, mul_comm t, ← hst, hab]⟩
  rw [← normalize_gcd, normalize_eq_one, gcd_isUnit_iff]
  exact hc.map (compRingHom h)

end Polynomial
