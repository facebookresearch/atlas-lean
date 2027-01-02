/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# The order of a nonzero element of a finite group with zero divides `q^m - 1`

In a finite group with zero with `q` elements, for instance a finite field, the multiplicative
order of every nonzero element divides `q^m - 1` for every natural number `m`. For finite fields
this is the remark that makes the exponent of the root test on the ATLAS roadmap page *A root
test for irreducible power compositions* an integer.

## Main results

* `FiniteField.orderOf_dvd_card_pow_sub_one`: the divisibility.
* `FiniteField.orderOf_dvd_card_pow_natDegree_sub_one`: the form with the page's hypotheses, for
  `q^m` with `m` the degree of a monic irreducible polynomial.
-/

public section

namespace FiniteField

/-- **The order of a nonzero element of a finite group with zero divides `q^m - 1`.** Let `G₀` be
a finite group with zero with `q` elements, for instance a finite field, and let `a ∈ G₀` be
nonzero. Then for every natural number `m`, the multiplicative order of `a` divides `q^m - 1`.
Corollary of Mathlib's `FiniteField.pow_card_sub_one_eq_one` and `Nat.sub_one_dvd_pow_sub_one`.
Its form under the hypotheses of the ATLAS roadmap page *A root test for irreducible power
compositions* is `FiniteField.orderOf_dvd_card_pow_natDegree_sub_one`.

Source: derived here. It is the general form of the remark on the ATLAS roadmap page *A root
test for irreducible power compositions*, which works in the setting of [L. Reis, *The action
of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited* (§3.1, p. 6)][reis2018action] (not
read; unverified); read in arXiv:1608.03915v2, titled there *The action of GL₂(𝔽q) on
irreducible polynomials over 𝔽q*, whose numbering is used. The paper does not state it. -/
theorem orderOf_dvd_card_pow_sub_one {G₀ : Type*} [GroupWithZero G₀] [Fintype G₀] {a : G₀}
    (ha : a ≠ 0) (m : ℕ) : orderOf a ∣ Fintype.card G₀ ^ m - 1 :=
  (orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one a ha)).trans
    (Nat.sub_one_dvd_pow_sub_one _ _)

/-- **The exponent of the power-composition root test is an integer.** Let `F_q` be a finite field
with `q` elements, let `a ∈ F_q` satisfy `a ≠ 0` and `a ≠ 1`, let `k` be the multiplicative order
of `a`, and let `F ∈ F_q[X]` be monic and irreducible, of degree `m`. Then `k` divides `q^m - 1`,
so `(q^m - 1)/k` is an integer. The hypotheses `a ≠ 1`, that `F` is monic and that `F` is
irreducible are not needed for the conclusion; they are kept because the page states the remark
under them. Corollary of `FiniteField.orderOf_dvd_card_pow_sub_one`.

Source: derived here. It is the remark on the ATLAS roadmap page *A root test for irreducible
power compositions*, which works in the setting of [L. Reis, *The action of GL₂(𝔽q) on
irreducible polynomials over 𝔽q, revisited* (§3.1, p. 6)][reis2018action] (not read;
unverified); read in arXiv:1608.03915v2, titled there *The action of GL₂(𝔽q) on irreducible
polynomials over 𝔽q*, whose numbering is used. The paper does not state it. -/
theorem orderOf_dvd_card_pow_natDegree_sub_one {Fq : Type*} [Field Fq] [Fintype Fq] {a : Fq}
    (ha₀ : a ≠ 0) (_ha₁ : a ≠ 1) {F : Polynomial Fq} (_hF : F.Monic) (_hirr : Irreducible F) :
    orderOf a ∣ Fintype.card Fq ^ F.natDegree - 1 :=
  orderOf_dvd_card_pow_sub_one ha₀ F.natDegree

end FiniteField
