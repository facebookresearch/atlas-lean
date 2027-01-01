/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.Finite.Basic
public import MathlibExt.FieldTheory.Finite.OrderDvdCardPowSubOne

/-!
# A root test for irreducible power compositions

For a finite field `F_q`, a nonzero element `a ≠ 1` of multiplicative order `k` and a monic
irreducible `F ∈ F_q[X]` of degree `m` with a root `α` in a field with `q^m` elements, the
composition `F(X^k)` is irreducible exactly when `α ≠ 0` and `α^((q^m - 1)/k)` has order `k`.
The test is stated here as a target. The divisibility `k ∣ q^m - 1`, which makes its exponent an
integer, is proved as `FiniteField.orderOf_dvd_card_pow_natDegree_sub_one`, under the page's
hypotheses, and in general form as `FiniteField.orderOf_dvd_card_pow_sub_one`.

Source: the ATLAS roadmap page *A root test for irreducible power compositions*, which derives
the test in the setting of [L. Reis, *The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q,
revisited* (§3.1, p. 6)][reis2018action] (not read; unverified); read in arXiv:1608.03915v2,
titled there *The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q*, whose numbering is
used. The paper introduces the number `L(n, k)` of monic irreducible compositions `F(X^k)` with
`F` of degree `n`, but does not state the test.
-/

public section

namespace WantedExt.RingTheory.PowerCompositionRootTestWanted

open Polynomial

/-- **A root test for irreducible power compositions.** Let `F_q` be a finite field with `q`
elements, let `a ∈ F_q` satisfy `a ≠ 0` and `a ≠ 1`, and let `k` be the multiplicative order of
`a`. Let `F ∈ F_q[X]` be monic and irreducible, of degree `m`, let `K` be a field with
`q^m` elements that is an algebra over `F_q`, and let `α ∈ K` be a root of `F`. Then the
composition `F(X^k)` is irreducible in `F_q[X]` if and only if `α ≠ 0` and `α^((q^m - 1)/k)` has
multiplicative order `k` in `K`. The division `(q^m - 1)/k` is exact, since `k` divides `q^m - 1`
(`FiniteField.orderOf_dvd_card_pow_natDegree_sub_one`).

Source: the ATLAS roadmap page *A root test for irreducible power compositions*, which derives
the test in the setting of [L. Reis, *The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q,
revisited* (§3.1, p. 6)][reis2018action] (not read; unverified); read in arXiv:1608.03915v2,
titled there *The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q*, whose numbering is
used. The paper introduces the number `L(n, k)` of monic irreducible compositions `F(X^k)` with
`F` of degree `n`, but does not state the test. -/
public theorem_wanted irreducible_comp_X_pow_orderOf_iff
    {Fq K : Type*} [Field Fq] [Fintype Fq] [Field K] [Fintype K] [Algebra Fq K]
    {a : Fq} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1) {F : Fq[X]} (hF : F.Monic) (hirr : Irreducible F)
    (hK : Fintype.card K = Fintype.card Fq ^ F.natDegree) {α : K} (hα : aeval α F = 0) :
    Irreducible (F.comp (X ^ orderOf a)) ↔
      α ≠ 0 ∧ orderOf (α ^ ((Fintype.card Fq ^ F.natDegree - 1) / orderOf a)) = orderOf a

end WantedExt.RingTheory.PowerCompositionRootTestWanted
