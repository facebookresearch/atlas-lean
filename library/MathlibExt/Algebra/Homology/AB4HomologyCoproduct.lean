/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! Native exact Nat coproducts preserve the homology functor. -/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasCoproducts.{v} C] [AB4 C]

instance homologyFunctor_preservesNatCoproducts (i : ℤ) :
    PreservesColimitsOfShape (Discrete ℕ) (homologyFunctor C (ComplexShape.down ℤ) i) := by
  haveI : HasCoproducts.{0} C := has_smallest_coproducts_of_hasCoproducts
  haveI : AB4OfSize.{0} C := by infer_instance
  haveI : HasExactColimitsOfShape (Discrete ℕ) C := by infer_instance
  haveI : PreservesColimitsOfShape (Discrete ℕ)
      (shortComplexFunctor C (ComplexShape.down ℤ) i) := by infer_instance
  haveI : PreservesColimitsOfShape (Discrete ℕ)
      (CategoryTheory.ShortComplex.homologyFunctor C) := by infer_instance
  change PreservesColimitsOfShape (Discrete ℕ)
    (shortComplexFunctor C (ComplexShape.down ℤ) i ⋙ CategoryTheory.ShortComplex.homologyFunctor C)
  infer_instance

/-- This comparison is the native preserved-colimit Iso, not an extra premise. -/
noncomputable def homologyNatColimitIso
    (F : Discrete ℕ ⥤ ChainComplex C ℤ) [HasColimit F] (i : ℤ) :
    (colimit F).homology i ≅ colimit (F ⋙ homologyFunctor C (ComplexShape.down ℤ) i) :=
  CategoryTheory.preservesColimitIso (homologyFunctor C (ComplexShape.down ℤ) i) F

@[reassoc] lemma ι_homologyNatColimitIso_inv
    (F : Discrete ℕ ⥤ ChainComplex C ℤ) [HasColimit F] (i : ℤ) (j : Discrete ℕ) :
    colimit.ι (F ⋙ homologyFunctor C (ComplexShape.down ℤ) i) j ≫
        (homologyNatColimitIso F i).inv = homologyMap (colimit.ι F j) i := by
  exact CategoryTheory.ι_preservesColimitIso_inv
    (homologyFunctor C (ComplexShape.down ℤ) i) F j

end HomologicalComplex
