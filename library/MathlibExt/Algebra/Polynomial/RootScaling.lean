/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.Finiteness

/-!
# Extracting a common scalar from the root factors of a finite subspace
-/

namespace RootScaling

open Polynomial

/-- Let $F$ be an extension of degree $n$ of a finite field $K$ of order $q$. Let $V$ be a
$k$-dimensional $K$-subspace of $F$ with $2 < k < n$, and let $c$ be a unit of $F$.
Then $|V|=q^k$, and in $F[X]$ one has
$$\prod_{v\in V}(X-cv)=c^{q^k}\prod_{v\in V}(c^{-1}X-v).$$
The count is `Module.card_eq_pow_finrank`, and the common factor comes from
`Finset.pow_card_mul_prod`.
The hypotheses `_hk`, `_hkn`, and `_hn` retain the stated dimension range and extension
degree but are not needed for the calculation.

Source: [E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, *Subspace Polynomials and Cyclic
Subspace Codes* (arXiv:1404.7739v3, §II, p. 2, standing range and exponent notation;
proof of Lemma 5, p. 5, the two products
indexed by V)][benSasson2016subspacev3] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Mathlib/FieldTheory/Finiteness.lean, lines 92–95,
Module.card_eq_pow_finrank)][mathlib-v4-36-0] (not read; unverified). -/
public theorem extract {K F : Type*} [Field K] [Field F] [Fintype K] [Finite F] [Algebra K F]
    {k n : ℕ} (_hk : 2 < k) (_hkn : k < n) (_hn : Module.finrank K F = n)
    (V : Submodule K F) [Fintype V] (hV : Module.finrank K V = k) (c : Fˣ) :
    Fintype.card V = Fintype.card K ^ k ∧
      (∏ v : V, ((X : F[X]) - C ((c : F) * v))) = C (c : F) ^ (Fintype.card K ^ k) *
        (∏ v : V, (C ((c : F)⁻¹) * X - C (v : F))) := by
  have hcard : Fintype.card V = Fintype.card K ^ k := by
    rw [Module.card_eq_pow_finrank (K := K) (V := V), hV]
  refine ⟨hcard, ?_⟩
  rw [← hcard, ← Finset.card_univ, Finset.pow_card_mul_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [mul_sub, ← mul_assoc, ← C_mul, ← C_mul, mul_inv_cancel₀ c.ne_zero, C_1, one_mul]

end RootScaling
