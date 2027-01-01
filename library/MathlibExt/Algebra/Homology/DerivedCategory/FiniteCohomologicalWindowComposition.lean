/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteCohomologicalWindowIntervals

/-!
# Finite windows under composition of triangulated functors

Structural amplitudes add. The comparison for the composite has input
interval [n-d-d',n-e-e'] and is characterized by the actual composite
images of the projection and inclusion. An actual comparison of the
composite with another functor transports this cospan by naturality.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC wC uD vD wD uE vE wE

namespace DerivedCategory.FiniteWindow

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory.{wE} E]
  (T : DerivedCategory C ⥤ DerivedCategory D) [T.CommShift ℤ] [T.IsTriangulated]
  (U : DerivedCategory D ⥤ DerivedCategory E) [U.CommShift ℤ] [U.IsTriangulated]
  (e d e' d' : ℤ) [StructuralAmplitude T e d] [StructuralAmplitude U e' d']
  (n : ℤ) (K : DerivedCategory C)

/-- The actual composite is computed from the sum of the structural amplitudes. -/
def compositeIso : (homologyFunctor E n).obj (U.obj (T.obj K)) ≅
    (homologyFunctor E n).obj (U.obj (T.obj ((window (n - d - d') (n - e - e')).obj K))) :=
  comparisonIso (T ⋙ U) (e + e') (d + d') n (n - d - d') (n - e - e')
    (by omega) (by omega) K

/-- The composite comparison retains the actual T-then-U images of both maps. -/
@[reassoc]
theorem compositeIso_cospan : (compositeIso T U e d e' d' n K).hom ≫
    (homologyFunctor E n).map (U.map (T.map ((TStructure.t.truncLEι (n - e - e')).app
      ((TStructure.t.truncGE (n - d - d')).obj K)))) =
        (homologyFunctor E n).map
          (U.map (T.map ((TStructure.t.truncGEπ (n - d - d')).app K))) :=
  comparisonIso_cospan (T ⋙ U) (e + e') (d + d') n (n - d - d') (n - e - e')
    (by omega) (by omega) K

variable (V : DerivedCategory C ⥤ DerivedCategory E) [V.CommShift ℤ] [V.IsTriangulated]
  [StructuralAmplitude V (e + e') (d + d')] (α : T ⋙ U ⟶ V)

/-- A noninvertible comparison of the composite transports its finite window. -/
theorem compositeIso_transformation :
    (homologyFunctor E n).map (α.app K) ≫
        (comparisonIso V (e + e') (d + d') n (n - d - d') (n - e - e')
          (by omega) (by omega) K).hom =
      (compositeIso T U e d e' d' n K).hom ≫
        (homologyFunctor E n).map (α.app ((window (n - d - d') (n - e - e')).obj K)) :=
  comparisonIso_transformation (T ⋙ U) V (e + e') (d + d') (e + e') (d + d') n
    (n - d - d') (n - e - e') (by omega) (by omega) (by omega) (by omega) α K

end DerivedCategory.FiniteWindow
