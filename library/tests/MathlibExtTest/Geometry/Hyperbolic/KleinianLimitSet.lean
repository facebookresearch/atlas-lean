/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Hyperbolic.KleinianLimitSet
import all MathlibExt.Geometry.Hyperbolic.KleinianGroup

/-! # Regression tests for the upper half-space Möbius action and limit-set basepoint invariance -/

noncomputable section

open MathlibExt.Hyperbolic MathlibExt.Hyperbolic.KleinianGroup
open scoped MatrixGroups

namespace MathlibExtTest.KleinianLimitSet

private def mkPSL (A : SL(2, ℂ)) : PSL(2, ℂ) :=
  QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) A

private def translation (b : ℂ) : SL(2, ℂ) := ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩

private def inversion : SL(2, ℂ) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private def trivial : KleinianGroup := ⟨⊥, inferInstance⟩

-- The bundled action agrees with `upperHalfSpaceImage` on horizontal translations.
example (b : ℂ) (x : UpperHalfSpace3) :
    (@SMul.smul _ _ upperHalfSpaceMobiusAction.val.toSMul (mkPSL (translation b)) x).1 = x.1 + b ∧
    (@SMul.smul _ _ upperHalfSpaceMobiusAction.val.toSMul (mkPSL (translation b)) x).2 = x.2 := by
  dsimp only [mkPSL]
  rw [upperHalfSpaceMobiusAction.prop]
  constructor
  · simp [upperHalfSpaceImage, denominator, translation, Complex.normSq_one]
  · apply Subtype.ext
    simp [upperHalfSpaceImage, denominator, translation, Complex.normSq_one]

-- The bundled action of the negation of the identity fixes every point of upper half-space.
example (x : UpperHalfSpace3) :
    @SMul.smul _ _ upperHalfSpaceMobiusAction.val.toSMul (mkPSL (-1)) x = x := by
  have hneg : mkPSL (-1) = 1 := by
    rw [mkPSL, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Matrix.SpecialLinearGroup.mem_center_iff.mpr ⟨-1, by norm_num, by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]⟩
  rw [hneg]
  exact upperHalfSpaceMobiusAction.val.one_smul x

-- The bundled action sends `(1, 1)` to `(-1/2, 1/2)` under the inversion matrix.
example :
    let x : UpperHalfSpace3 := (1, ⟨1, zero_lt_one⟩)
    let y := @SMul.smul _ _ upperHalfSpaceMobiusAction.val.toSMul (mkPSL inversion) x
    y.1 = -(1 / 2 : ℂ) ∧ y.2.val = 1 / 2 := by
  dsimp only [mkPSL]
  rw [upperHalfSpaceMobiusAction.prop]
  constructor
  · simp [upperHalfSpaceImage, denominator, inversion, Complex.normSq_one]
    norm_num
  · simp [upperHalfSpaceImage, denominator, inversion, Complex.normSq_one]
    norm_num

-- The bundled action respects multiplication in `PSL(2, ℂ)`.
example (γ₁ γ₂ : PSL(2, ℂ)) (x : UpperHalfSpace3) :
    @SMul.smul _ _ upperHalfSpaceMobiusAction.val.toSMul (γ₁ * γ₂) x =
      @SMul.smul _ _ upperHalfSpaceMobiusAction.val.toSMul γ₁
        (@SMul.smul _ _ upperHalfSpaceMobiusAction.val.toSMul γ₂ x) :=
  upperHalfSpaceMobiusAction.val.mul_smul γ₁ γ₂ x

-- The limit set at any basepoint equals the limit set at `(0, 1)`.
example (Γ : KleinianGroup) (x : UpperHalfSpace3) :
    Γ.limitSetAt x = Γ.limitSet :=
  limitSetAt_eq_limitSet Γ x

-- The limit set of the trivial group at any basepoint equals its limit set at `(0, 1)`.
example (x : UpperHalfSpace3) :
    trivial.limitSetAt x = trivial.limitSet :=
  limitSetAt_eq_limitSet trivial x

end MathlibExtTest.KleinianLimitSet
