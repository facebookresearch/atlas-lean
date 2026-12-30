/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ThetaOppositeWeightAction
import Mathlib.Tactic.NormNum

/-!
# Evaluating the nodal action on rational points

The unit `2` sends `(0, 1)` to `(0, 1/2)` on the reducible fiber and `(3, 2)`
to `(6, 1)` on the fiber `st = 6`.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.ThetaOppositeWeightAction

open MathlibExt.AlgebraicGeometry.ThetaQuotientSources
open WantedExt.AlgebraicGeometry.ThetaQuotientSources

private def atTwo : LaurentPolynomial ℚ →ₐ[ℚ] ℚ where
  __ := LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 2 (by norm_num))
  commutes' r := LaurentPolynomial.eval₂_C ..

open MvPolynomial (CrossingQuotient)

private def point (π s t : ℚ) (h : s * t = π) : NodeRing ℚ π →ₐ[ℚ] ℚ :=
  CrossingQuotient.lift π s t h

private def rescale (π s t : ℚ) (h : s * t = π) : NodeRing ℚ π →ₐ[ℚ] ℚ :=
  (Algebra.TensorProduct.productMap atTwo (point π s t h)).comp (oppositeWeightAction ℚ π).coaction

private theorem rescale_s (π s t : ℚ) (h : s * t = π) :
    rescale π s t h (nodeS ℚ π) = 2 * s := by
  rw [rescale, AlgHom.comp_apply, (oppositeWeightAction ℚ π).coaction_s,
    Algebra.TensorProduct.productMap_apply_tmul]
  change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T 1) *
    CrossingQuotient.lift π s t h (CrossingQuotient.U π) = _
  rw [CrossingQuotient.lift_U]
  simp [LaurentPolynomial.eval₂_T]

private theorem rescale_t (π s t : ℚ) (h : s * t = π) :
    rescale π s t h (nodeT ℚ π) = 2⁻¹ * t := by
  rw [rescale, AlgHom.comp_apply, (oppositeWeightAction ℚ π).coaction_t,
    Algebra.TensorProduct.productMap_apply_tmul]
  change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T (-1)) *
    CrossingQuotient.lift π s t h (CrossingQuotient.V π) = _
  rw [CrossingQuotient.lift_V]
  simp [LaurentPolynomial.eval₂_T]

example : let f := rescale 0 0 1 (by norm_num)
    (f (nodeS ℚ 0), f (nodeT ℚ 0)) = (0, 1 / 2) := by
  norm_num [rescale_s, rescale_t]

example : let f := rescale 6 3 2 (by norm_num)
    (f (nodeS ℚ 6), f (nodeT ℚ 6)) = (6, 1) := by
  norm_num [rescale_s, rescale_t]

end MathlibExtTest.AlgebraicGeometry.ThetaOppositeWeightAction
