/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedFruitDiophantineWeierstrassTorsionNotPrimePowIntegral
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.NormNum

/-!
# Tests for torsion-coordinate integrality

Rational points of order six on a Weierstrass curve with integer coefficients whose base
change to ℚ is elliptic have integer coordinates. A nonintegral rational point of order two
on an elliptic integral model illustrates the prime-power exclusion.

Source: Satyabrat Sahoo and Shanta Laishram, *Generalized Fruit Diophantine Equation over
Number Fields*, INTEGERS 26 (2026), Article A21, Theorem 5 (`integers-2026-A21-thm-5`),
quoted from Silverman, *The Arithmetic of Elliptic Curves*.
-/

open NumberField

namespace MathlibExtTest.NumberTheory
namespace GeneralizedFruitDiophantineWeierstrassTorsionNotPrimePowIntegral

example (W : WeierstrassCurve (𝓞 ℚ)) [(W.baseChange ℚ).IsElliptic]
    (x y : ℚ) (h : (W.baseChange ℚ).toAffine.Nonsingular x y)
    (hm : addOrderOf (WeierstrassCurve.Affine.Point.some x y h) = 6) :
    ∃ a b : ℤ, x = a ∧ y = b := by
  have hm' : 2 ≤ addOrderOf (WeierstrassCurve.Affine.Point.some x y h) := by
    rw [hm]
    decide
  have hpp : ¬ IsPrimePow (addOrderOf (WeierstrassCurve.Affine.Point.some x y h)) := by
    rw [hm]
    decide
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ :=
    MetaMathlibExt.weierstrass_torsion_not_primePow_integral ℚ W x y h hm' hpp
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp u.isIntegral_coe
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp v.isIntegral_coe
  exact ⟨a, b, hu.symm.trans ha.symm, hv.symm.trans hb.symm⟩

private def halfTorsionCurve : WeierstrassCurve (𝓞 ℚ) := ⟨1, 4, 0, 1, 0⟩

private instance : (halfTorsionCurve.baseChange ℚ).IsElliptic := by
  constructor
  norm_num [halfTorsionCurve, WeierstrassCurve.baseChange, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    isUnit_iff_ne_zero, map_ofNat]

private theorem halfTorsion_nonsingular :
    (halfTorsionCurve.baseChange ℚ).toAffine.Nonsingular (-1 / 4) (1 / 8) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  norm_num [WeierstrassCurve.Affine.equation_iff, halfTorsionCurve,
    WeierstrassCurve.baseChange, WeierstrassCurve.toAffine, map_ofNat]

example :
    addOrderOf (WeierstrassCurve.Affine.Point.some (-1 / 4) (1 / 8)
      halfTorsion_nonsingular) = 2 ∧ (-1 / 4 : ℚ).den ≠ 1 ∧ (1 / 8 : ℚ).den ≠ 1 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply addOrderOf_eq_prime
  · rw [two_nsmul]
    apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
    norm_num [WeierstrassCurve.Affine.negY, halfTorsionCurve, WeierstrassCurve.baseChange,
      WeierstrassCurve.toAffine]
  · exact WeierstrassCurve.Affine.Point.some_ne_zero _

end GeneralizedFruitDiophantineWeierstrassTorsionNotPrimePowIntegral
end MathlibExtTest.NumberTheory
