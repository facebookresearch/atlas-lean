/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.TwistedLaurent
import Mathlib.Basic.Complex.Basic

/-! Tests of the skew Laurent rules at positive and negative exponents. -/

open Multiplicative TwistedLaurent

variable {K : Type*} [Field K] (σ : RingAut K) (hσ : IsOfFinOrder σ)

-- Expand a sum with all coefficients on the left.
example (p q : S K) :
    letI := MulSemiringAction.compHom K (zpowersHom (RingAut K) σ)
    p + q = ∑ i ∈ (p + q).coeff.support, term 0 (p.coeff i + q.coeff i) * term i.toAdd 1 := by
  obtain ⟨expand, add, _, left, _⟩ := rules σ hσ
  refine (expand (p + q)).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [add, left]

-- Conjugating constants in opposite directions realizes the automorphism and its inverse.
example (a : K) :
    letI := MulSemiringAction.compHom K (zpowersHom (RingAut K) σ)
    X * term 0 a * Y = term 0 (σ a) ∧ Y * term 0 a * X = term 0 (σ.symm a) := by
  let : MulSemiringAction (Multiplicative ℤ) K :=
    MulSemiringAction.compHom K (zpowersHom (RingAut K) σ)
  obtain ⟨_, _, _, _, xy, yx, x, y⟩ := rules σ hσ
  rw [x, y, mul_assoc, mul_assoc, xy, yx, mul_one, mul_one]
  exact ⟨rfl, rfl⟩

-- Complex conjugation has period two, but degree −2 is different from degree zero.
example :
    letI := MulSemiringAction.compHom ℂ (zpowersHom (RingAut ℂ) starRingAut)
    Y * term (-1) Complex.I = term (-2) (-Complex.I) ∧ term (-2) (1 : ℂ) ≠ 1 := by
  have h : IsOfFinOrder (starRingAut : RingAut ℂ) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, ?_⟩
    rw [pow_two]
    exact RingEquiv.ext fun z => star_star z
  constructor
  · have mul := (rules starRingAut h).2.2.1
    unfold Y
    rw [mul, one_mul, zpow_neg, zpow_one]
    exact congrArg (term (-2)) Complex.conj_I
  · rw [SkewMonoidAlgebra.one_def, term, Ne, SkewMonoidAlgebra.single_left_inj one_ne_zero]
    decide
