/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexSequenceCoefficientNaturality
public import MathlibExt.Algebra.Homology.NativeFunctorComplexIntrinsicRestrictionExactness

/-!
# Mixed original source and coefficient coherence of intrinsic sequences

Native coefficient naturality supplies the actual mixed rectangle
for original sequence source maps and two coefficient transformations.
The first, middle and last original components retain the same
noncommutative order. Index restriction reads the original component
at the selected object, with no coverage or exactness hypothesis for
the coherence equations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uK vK uD vD uE vE uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {K : Type uK} [Category.{vK} K]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {ι : Type uI} {c : ComplexShape ι}
  {H₁ H₂ H₃ : D ⥤ E} [H₁.Additive] [H₂.Additive] [H₃.Additive]

local notation "R" F => (Functor.whiskeringRight J D E).obj F
local notation "B" F => (R F).mapHomologicalComplex c
local notation "A" S => S.map functorToComplexOfFunctors
local notation "M" F f =>
  (B F).mapShortComplex.map (functorToComplexOfFunctors.mapShortComplex.map f)

/-- The actual original sequence source map retains the first degree and diagram component. -/
theorem ofFunctorShortComplexCoefficient_source_τ₁
    {S U : ShortComplex (J ⥤ HomologicalComplex D c)} (f : S ⟶ U)
    (i : ι) (j : J) : ((M H₁ f).τ₁.f i).app j = H₁.map ((f.τ₁.app j).f i) := rfl

/-- The actual original sequence source map retains the middle degree and diagram component. -/
theorem ofFunctorShortComplexCoefficient_source_τ₂
    {S U : ShortComplex (J ⥤ HomologicalComplex D c)} (f : S ⟶ U)
    (i : ι) (j : J) : ((M H₁ f).τ₂.f i).app j = H₁.map ((f.τ₂.app j).f i) := rfl

/-- The actual original sequence source map retains the last degree and diagram component. -/
theorem ofFunctorShortComplexCoefficient_source_τ₃
    {S U : ShortComplex (J ⥤ HomologicalComplex D c)} (f : S ⟶ U)
    (i : ι) (j : J) : ((M H₁ f).τ₃.f i).app j = H₁.map ((f.τ₃.app j).f i) := rfl

/-- Two coefficient stages retain the actual original mixed source rectangle. -/
theorem ofFunctorShortComplexCoefficient_mixed
    {S U : ShortComplex (J ⥤ HomologicalComplex D c)} (f : S ⟶ U)
    (a : H₁ ⟶ H₂) (b : H₂ ⟶ H₃) :
    M H₁ f ≫ ofFunctorShortComplexCoefficient U a ≫
        ofFunctorShortComplexCoefficient U b =
      ofFunctorShortComplexCoefficient S a ≫
        ofFunctorShortComplexCoefficient S b ≫ M H₃ f := by
  rw [← Category.assoc, ofFunctorShortComplexCoefficient_source f a, Category.assoc,
    ofFunctorShortComplexCoefficient_source f b, ← Category.assoc]

/-- The actual first source component keeps coefficient order in the mixed original rectangle. -/
theorem ofFunctorShortComplexCoefficient_mixed_first_component
    {S U : ShortComplex (J ⥤ HomologicalComplex D c)} (f : S ⟶ U)
    (a : H₁ ⟶ H₂) (b : H₂ ⟶ H₃) (i : ι) (j : J) :
    H₁.map ((f.τ₁.app j).f i) ≫ a.app ((U.X₁.obj j).X i) ≫
        b.app ((U.X₁.obj j).X i) =
      a.app ((S.X₁.obj j).X i) ≫ b.app ((S.X₁.obj j).X i) ≫
        H₃.map ((f.τ₁.app j).f i) := by
  rw [← Category.assoc, a.naturality, Category.assoc, b.naturality, ← Category.assoc]

/-- Restricting the original sequence retains the actual selected coefficient component. -/
theorem ofFunctorShortComplexCoefficient_restrict_first
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (L : K ⥤ J)
    (a : H₁ ⟶ H₂) (i : ι) (k : K) :
    ((ofFunctorShortComplexCoefficient
      (S.map ((Functor.whiskeringLeft K J (HomologicalComplex D c)).obj L)) a).τ₁.f i).app k =
      ((ofFunctorShortComplexCoefficient S a).τ₁.f i).app (L.obj k) := rfl

/-- Restricting the original sequence retains the actual selected middle coefficient component. -/
theorem ofFunctorShortComplexCoefficient_restrict_middle
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (L : K ⥤ J)
    (a : H₁ ⟶ H₂) (i : ι) (k : K) :
    ((ofFunctorShortComplexCoefficient
      (S.map ((Functor.whiskeringLeft K J (HomologicalComplex D c)).obj L)) a).τ₂.f i).app k =
      ((ofFunctorShortComplexCoefficient S a).τ₂.f i).app (L.obj k) := rfl

/-- Restricting the original sequence retains the actual selected last coefficient component. -/
theorem ofFunctorShortComplexCoefficient_restrict_last
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (L : K ⥤ J)
    (a : H₁ ⟶ H₂) (i : ι) (k : K) :
    ((ofFunctorShortComplexCoefficient
      (S.map ((Functor.whiskeringLeft K J (HomologicalComplex D c)).obj L)) a).τ₃.f i).app k =
      ((ofFunctorShortComplexCoefficient S a).τ₃.f i).app (L.obj k) := rfl

end HomologicalComplex
