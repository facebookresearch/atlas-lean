/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductPrefixFunctorTransport
public import MathlibExt.Algebra.Homology.ProductTotalPrefixLimit

/-!
# Functor transport of the original product-total prefix cone

Preservation of the specified prefix-diagram limit identifies the functor
image of the original chosen unop total with the limit of the images of its
same finite prefixes. The cone and every projection remain the images of
their original cochain maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uI

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {I : Type uI} {c : ComplexShape I}
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
  (H : HomologicalComplex C (ComplexShape.down ℤ).symm ⥤ HomologicalComplex D c)
  [PreservesLimit (productTotalNativePrefixFunctor M hneg) H]

local instance productTotalFunctorTransport_family_hasProduct (n : ℤ) :
    HasProduct (productTotalNatFamily M n) := productTotalNatHasProduct M hneg n

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "b" => productTotalNatDiagonal M
local notation "a" => productTotalNatEarlier M
local notation "h" => productTotalNatDifferential_rows M hneg
local notation "F" => productTotalNativePrefixFunctor M hneg

local instance productTotalFunctorTransport_preservesPrefix :
    PreservesLimit (countableProductPrefixFunctor K X χ b a h) H := by
  change PreservesLimit F H
  infer_instance

/-- Native preservation transports the actual original total-prefix cone. -/
def productTotalPrefixFunctorMapConeIsLimit :
    IsLimit (H.mapCone (productTotalNativePrefixCone M hneg)) :=
  isLimitOfPreserves H (productTotalNativePrefixConeIsLimit M hneg)

/-- The same original total, after the functor, is the limit of its mapped actual prefixes. -/
def productTotalPrefixFunctorLimitIso : H.obj K ≅ limit (F ⋙ H) :=
  countableProductPrefixFunctorLimitIso K X χ b a h H

/-- The computed comparison reads the image of the original total prefix projection. -/
@[reassoc (attr := simp)]
theorem productTotalPrefixFunctorLimitIso_hom_projection (z : OrderDual ℤ) :
    (productTotalPrefixFunctorLimitIso M hneg H).hom ≫ limit.π (F ⋙ H) z =
      H.map (countableProductPrefixProjection K X χ b a h (z : ℤ).toNat) :=
  countableProductPrefixFunctorLimitIso_hom_projection K X χ b a h H z

/-- The inverse chart retains that same original mapped cochain projection. -/
@[reassoc (attr := simp)]
theorem productTotalPrefixFunctorLimitIso_inv_projection (z : OrderDual ℤ) :
    (productTotalPrefixFunctorLimitIso M hneg H).inv ≫
        H.map (countableProductPrefixProjection K X χ b a h (z : ℤ).toNat) =
      limit.π (F ⋙ H) z :=
  countableProductPrefixFunctorLimitIso_inv_projection K X χ b a h H z

end HomologicalComplex₂
