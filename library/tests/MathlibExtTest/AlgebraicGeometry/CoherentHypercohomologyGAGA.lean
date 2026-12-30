/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentHypercohomologyGAGA

/-!
# Tests for the comparison of algebraic and analytic hypercohomology

The comparison map is an isomorphism of groups for every bounded complex of modules with finitely
presented terms. The examples show bijectivity for a finitely presented module in degree zero and
that the analytic Hom group is subsingleton in negative degrees for any module in degree zero.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.CoherentAnalyticHypercohomology
open MathlibExt.AlgebraicGeometry.CoherentHypercohomologyGAGA
open WantedExt.AlgebraicGeometry.CoherentHypercohomologyGAGAWanted

namespace MathlibExtTest.AlgebraicGeometry.CoherentHypercohomologyGAGA

attribute [local instance] HasDerivedCategory.standard

variable (X : ComplexScheme) (d : ℕ) [SmoothOfRelativeDimension d X.hom] [IsProper X.hom]
  [AnalyticManifold X d] [RegularFunctions X d] [PreservesFiniteLimits (pullback X d)]

/-- The comparison map as an isomorphism of groups. -/
def comparisonEquiv (K : CochainComplex X.left.Modules ℤ) (a b : ℤ) [K.IsStrictlyGE a]
    [K.IsStrictlyLE b] [∀ i : ℤ, SheafOfModules.IsFinitePresentation (K.X i)] (n : ℤ) :
    AlgebraicHypercohomology X K n ≃+ AnalyticHypercohomology X d K n :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (comparison X d K n) (comparison_add X d K n))
    (comparison_bijective X d K a b n)

/-- One finitely presented module in degree zero. -/
example (F : X.left.Modules) [SheafOfModules.IsFinitePresentation F] (n : ℤ) :
    Function.Bijective
      (comparison X d ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj F) n) :=
  comparison_bijective_of_comparable X d _
    ((comparable X d).prop_of_iso
      ((DerivedCategory.singleFunctorIsoCompQ X.left.Modules 0).app F)
      (comparable_single X d F)) n

/-- For a module in degree zero, the analytic Hom group is subsingleton in negative degrees. -/
example (F : X.left.Modules) (n : ℤ) (hn : n < 0) :
    Subsingleton ((derivedPullback X d).obj (algebraicUnit X) ⟶
      (derivedPullback X d).obj
        (((DerivedCategory.singleFunctor X.left.Modules 0).obj F)⟦n⟧)) :=
  subsingleton_hom_of_neg X d F n hn

end MathlibExtTest.AlgebraicGeometry.CoherentHypercohomologyGAGA
