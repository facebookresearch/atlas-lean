/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.LeftDerivedMinus

/-!
# Natural transformations of bounded-above left derived functors

For abelian `C,D` with independently chosen derived categories for the two categories, and
enough projectives in `C`, a natural transformation between additive
functors induces `NatTrans.leftDerivedFunctorMinus`.

It is Mathlib's `Functor.leftDerivedNatTrans` for the counits
`Q C ⋙ LF ⟶ F.mapCochainComplexMinus ⋙ Q D`. Its identity, composition, counit-square,
and natural-isomorphism laws are the derived-transformation laws.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe uC vC uD vD wC wD

namespace DerivedCategory.LeftDerivedMinus

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F₁ F₂ : C ⥤ D} [F₁.Additive] [F₂.Additive]

/-- For additive functors from a preadditive `C` to an abelian `D` with a chosen derived
category of `D`, the induced termwise transformation of bounded-above complexes
(`CochainComplex.Minus C`) followed by localization. Additive functors between abelian
categories are a special case. -/
@[implicit_reducible]
def underivedMap (τ : F₁ ⟶ F₂) : underived F₁ ⟶ underived F₂ :=
  Functor.whiskerRight τ.mapCochainComplexMinus (DerivedCategory.Minus.Q D)

end DerivedCategory.LeftDerivedMinus

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wC} C]
  [HasDerivedCategory.{wD} D]
  [EnoughProjectives C] {F₁ F₂ : C ⥤ D} [F₁.Additive] [F₂.Additive]

/-- For additive functors between abelian `C,D` with enough projectives in `C`, and chosen
derived categories of `C,D`, the induced left derived
transformation. -/
@[implicit_reducible]
def leftDerivedFunctorMinus (τ : F₁ ⟶ F₂) :
    F₁.leftDerivedFunctorMinus ⟶ F₂.leftDerivedFunctorMinus :=
  Functor.leftDerivedNatTrans F₁.leftDerivedFunctorMinus F₂.leftDerivedFunctorMinus
    F₁.leftDerivedFunctorMinusCounit F₂.leftDerivedFunctorMinusCounit
    (CochainComplex.Minus.quasiIso C) (DerivedCategory.LeftDerivedMinus.underivedMap τ)

end CategoryTheory.NatTrans

end
