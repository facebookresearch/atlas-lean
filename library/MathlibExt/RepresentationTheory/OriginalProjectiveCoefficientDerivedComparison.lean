/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Actual coefficient maps commute with chosen native projective-resolution charts

The native derived coefficient component is computed through the chosen
projective resolution. Canceling its target chart yields the actual comparison
square with the homology map of the original coefficient transformation.
This is the coefficient direction, distinct from source-object naturality.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace MathlibExt.OriginalFiniteCyclicCoefficients

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasProjectiveResolutions C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **Actual derived coefficient maps commute with the original chosen resolution chart.**
Fix abelian categories \(C,D\), actual projective resolutions in \(C\), additive
functors \(F,G:C\to D\), an original coefficient transformation \(a:F\to G\),
and an original projective resolution \(P\) of \(X\in C\). In degree \(n\), let
\(E_F:L_nF(X)\simeq H_n(F(P))\) and \(E_G:L_nG(X)\simeq H_n(G(P))\) be the
existing native charts. Then
\[L_n(a)_X E_G=E_F H_n(a_P).\]
The map \(H_n(a_P)\) comes from the actual original coefficient transformation.

Source: derived here.
-/
theorem originalProjectiveDerivedCoefficient_chart_square
    {F G : C ⥤ D} [F.Additive] [G.Additive] (a : F ⟶ G)
    {X : C} (P : ProjectiveResolution X) (n : ℕ) :
    (NatTrans.leftDerived a n).app X ≫ (P.isoLeftDerivedObj G n).hom =
      (P.isoLeftDerivedObj F n).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).map
          ((NatTrans.mapHomologicalComplex a _).app P.complex) := by
  rw [P.leftDerived_app_eq a n]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The original chosen-resolution chart reconstructs the actual derived coefficient.**
For \(C,D,F,G,a,P,X,n,E_F,E_G\) above, the actual coefficient component is
\[L_n(a)_X=E_F H_n(a_P)E_G^{-1}.\]
This is the existing native resolution computation, with the original coefficient
map and no assumed comparison square or desired derived isomorphism.

Source: derived here.
-/
theorem originalProjectiveDerivedCoefficient_chart_conjugation
    {F G : C ⥤ D} [F.Additive] [G.Additive] (a : F ⟶ G)
    {X : C} (P : ProjectiveResolution X) (n : ℕ) :
    (NatTrans.leftDerived a n).app X =
      (P.isoLeftDerivedObj F n).hom ≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).map
          ((NatTrans.mapHomologicalComplex a _).app P.complex) ≫
        (P.isoLeftDerivedObj G n).inv :=
  P.leftDerived_app_eq a n

/-- **A zero actual coefficient homology map gives a zero derived coefficient component.**
With the original chosen resolution and coefficient data above, suppose the
actual homology map \(H_n(a_P)\) is zero. Then
\[L_n(a)_X=0.\]
The hypothesis concerns the actual mapped resolution; no vanishing conclusion
or zero-map assignment instance is supplied as a premise.

Source: derived here.
-/
theorem originalProjectiveDerivedCoefficient_zero_of_resolution_homology_zero
    {F G : C ⥤ D} [F.Additive] [G.Additive] (a : F ⟶ G)
    {X : C} (P : ProjectiveResolution X) (n : ℕ)
    (ha : (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).map
      ((NatTrans.mapHomologicalComplex a _).app P.complex) = 0) :
    (NatTrans.leftDerived a n).app X = 0 := by
  rw [originalProjectiveDerivedCoefficient_chart_conjugation a P n, ha]
  simp only [zero_comp, comp_zero]

end MathlibExt.OriginalFiniteCyclicCoefficients
