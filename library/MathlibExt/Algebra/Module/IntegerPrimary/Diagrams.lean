/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.CategoryFunctors

/-!
# Original coefficient diagrams in native integer primary support

Composition with the actual native support and quotient functors gives the two
coefficient diagrams. Original natural transformations, subtype inclusions and
quotient projections are retained by native whiskering. Reindexing is ordinary
functor composition and introduces no chosen comparison isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ModuleCat

universe u v w w' z z'

variable (R : Type u) [Ring R] (p : ℤ)
variable {J : Type w} [Category.{w'} J] {K : Type z} [Category.{z'} K]

/-- The original coefficient diagram restricts to its native integer primary support. -/
def integerPrimaryDiagram (F : J ⥤ ModuleCat.{v} R) : J ⥤ ModuleCat.{v} R :=
  F ⋙ integerPrimaryFunctor R p

/-- The original coefficient diagram descends to its native primary quotient. -/
def integerPrimaryQuotientDiagram (F : J ⥤ ModuleCat.{v} R) : J ⥤ ModuleCat.{v} R :=
  F ⋙ integerPrimaryQuotientFunctor R p

/-- Original coefficient transformations retain their actual primary components. -/
def integerPrimaryDiagramMap {F G : J ⥤ ModuleCat.{v} R} (η : F ⟶ G) :
    integerPrimaryDiagram R p F ⟶ integerPrimaryDiagram R p G :=
  whiskerRight η (integerPrimaryFunctor R p)

/-- Original coefficient transformations retain their actual quotient components. -/
def integerPrimaryQuotientDiagramMap {F G : J ⥤ ModuleCat.{v} R} (η : F ⟶ G) :
    integerPrimaryQuotientDiagram R p F ⟶ integerPrimaryQuotientDiagram R p G :=
  whiskerRight η (integerPrimaryQuotientFunctor R p)

/-- The original primary subtype is natural on every coefficient diagram. -/
def integerPrimaryDiagramSubtype (F : J ⥤ ModuleCat.{v} R) :
    integerPrimaryDiagram R p F ⟶ F := whiskerLeft F (integerPrimarySubtype R p)

/-- The original quotient projection is natural on every coefficient diagram. -/
def integerPrimaryDiagramProjection (F : J ⥤ ModuleCat.{v} R) :
    F ⟶ integerPrimaryQuotientDiagram R p F := whiskerLeft F (integerPrimaryProjection R p)

/-- Reindexing retains the original primary coefficients and objects. -/
theorem integerPrimaryDiagram_reindex (T : K ⥤ J) (F : J ⥤ ModuleCat.{v} R) :
    integerPrimaryDiagram R p (T ⋙ F) = T ⋙ integerPrimaryDiagram R p F := rfl

/-- Reindexing retains the original quotient coefficients and objects. -/
theorem integerPrimaryQuotientDiagram_reindex (T : K ⥤ J) (F : J ⥤ ModuleCat.{v} R) :
    integerPrimaryQuotientDiagram R p (T ⋙ F) = T ⋙ integerPrimaryQuotientDiagram R p F := rfl

/-- Reindexing original coefficient transformations retains every primary component. -/
theorem integerPrimaryDiagramMap_reindex (T : K ⥤ J) {F G : J ⥤ ModuleCat.{v} R}
    (η : F ⟶ G) : integerPrimaryDiagramMap R p (whiskerLeft T η) =
      whiskerLeft T (integerPrimaryDiagramMap R p η) := rfl

/-- Reindexing original coefficient transformations retains every quotient component. -/
theorem integerPrimaryQuotientDiagramMap_reindex (T : K ⥤ J) {F G : J ⥤ ModuleCat.{v} R}
    (η : F ⟶ G) : integerPrimaryQuotientDiagramMap R p (whiskerLeft T η) =
      whiskerLeft T (integerPrimaryQuotientDiagramMap R p η) := rfl

end ModuleCat
