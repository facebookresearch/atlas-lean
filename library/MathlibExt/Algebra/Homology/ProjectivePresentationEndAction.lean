/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationQuotientComparisonAdditive
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Endomorphism actions from quotient-object transport

The native endomorphism monoid map of the additive correction functor is a ring
map. The module-category endomorphism ring chart turns it into linear operators
on the complete correction cokernel. Its source is the opposite induced category,
so its original quotient maps act in the required contravariant order.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits Opposite

variable {D : Type u} [Category.{v} D] [Abelian D]
  {U V : D} (B : U ⟶ V) (P : ProjectiveQuotientPresentationCategory D)

/-- The native monoid map of the correction functor is additive on all quotient endomorphisms. -/
def presentationCorrectionEndRingMap :
    End (op P) →+* End ((projectivePresentationCorrectionFunctor B).obj (op P)) where
  toFun := (projectivePresentationCorrectionFunctor B).mapEnd (op P)
  map_one' := ((projectivePresentationCorrectionFunctor B).mapEnd (op P)).map_one
  map_mul' := ((projectivePresentationCorrectionFunctor B).mapEnd (op P)).map_mul
  map_zero' := by
    apply End.ext
    exact (projectivePresentationCorrectionFunctor B).map_zero
  map_add' _ _ := by
    apply End.ext
    exact (projectivePresentationCorrectionFunctor B).map_add

/-- The native module endomorphism chart gives actual linear quotient-endomorphism operators. -/
def presentationCorrectionEndAction :
    End (op P) →+* Module.End ℤ
      ((projectivePresentationCorrectionFunctor B).obj (op P)) :=
  (ModuleCat.endRingEquiv ((projectivePresentationCorrectionFunctor B).obj (op P))).toRingHom.comp
    (presentationCorrectionEndRingMap B P)

/-- Every operator is the canonical pullback of the original quotient-object endomorphism. -/
theorem presentationCorrectionEndAction_apply (q : End (op P))
    (x : (projectivePresentationCorrectionFunctor B).obj (op P)) :
    letI : Projective P.sequence.X₂ := P.middleProjective
    presentationCorrectionEndAction B P q x =
      projectivePresentationQuotientPullback B P.shortExact q.asHom.unop.hom x := by
  letI : Projective P.sequence.X₂ := P.middleProjective
  rfl

/-- The identity quotient endomorphism acts as the identity operator on every correction class. -/
@[simp]
theorem presentationCorrectionEndAction_one
    (x : (projectivePresentationCorrectionFunctor B).obj (op P)) :
    presentationCorrectionEndAction B P 1 x = x := by
  rw [(presentationCorrectionEndAction B P).map_one]
  rfl

/-- Addition of quotient endomorphisms adds their original correction-class operators. -/
theorem presentationCorrectionEndAction_add (q r : End (op P))
    (x : (projectivePresentationCorrectionFunctor B).obj (op P)) :
    presentationCorrectionEndAction B P (q + r) x =
      presentationCorrectionEndAction B P q x + presentationCorrectionEndAction B P r x := by
  rw [(presentationCorrectionEndAction B P).map_add]
  rfl

/-- The native opposite-category multiplication retains composition of the linear operators. -/
theorem presentationCorrectionEndAction_mul (q r : End (op P))
    (x : (projectivePresentationCorrectionFunctor B).obj (op P)) :
    presentationCorrectionEndAction B P (q * r) x =
      presentationCorrectionEndAction B P q (presentationCorrectionEndAction B P r x) := by
  rw [(presentationCorrectionEndAction B P).map_mul]
  rfl

/-- Every quotient endomorphism acts by an integer-linear map on the full correction cokernel. -/
theorem presentationCorrectionEndAction_zsmul (q : End (op P)) (n : ℤ)
    (x : (projectivePresentationCorrectionFunctor B).obj (op P)) :
    presentationCorrectionEndAction B P q (n • x) =
      n • presentationCorrectionEndAction B P q x :=
  (presentationCorrectionEndAction B P q).map_smul n x

end CategoryTheory.ShortComplex
