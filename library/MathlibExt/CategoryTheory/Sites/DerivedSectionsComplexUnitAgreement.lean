/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Sites.BoundedTotalDerivedSections
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedComplexUnitComparison

/-!
# The complex-level derived-sections comparison preserves termwise sections

The bounded-below and total derived global-sections models have their canonical
comparison on the whole bounded-below derived category. Applying cohomology to
the original termwise unit gives the same map into total derived sections through
that comparison. These equalities concern complexes of abelian sheaves, not only
single sheaves or degree-zero sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace CategoryTheory.SmallSiteDerivedSections

universe uC vC uA vA wS wA

variable {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
variable (A : Type uA) [Category.{vA} A] [Abelian A]
variable [EssentiallySmall.{vA} C] [IsGrothendieckAbelian.{vA} A]
variable [HasSheafify ((equivSmallModel.{vA} C).inverse.inducedTopology J) A]
variable [HasDerivedCategory.{wS} (Sheaf J A)] [HasDerivedCategory.{wA} A]

/-- The bounded termwise-sections map lands in the cohomology of the bounded derived model.

It starts at \(H^n(\Gamma K)\), uses the native cochain-to-derived homology
chart, and applies \(H^n\) to the original unit \(\Gamma K\to R^+\Gamma K\). -/
def termwiseCohomologyUnitPlus (K : CochainComplex.Plus (Sheaf J A)) (n : ℤ) :
    (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj).homology n ⟶
      (hypercohomologyPlus J A n).obj (DerivedCategory.Plus.Q.obj K) :=
  (DerivedCategory.homologyFunctorFactors A n).inv.app _ ≫
    (DerivedCategory.homologyFunctor A n).map
      ((DerivedCategory.Plus.ι (C := A)).map
        ((globalSections J A).rightDerivedFunctorPlusUnit.app K))

/-- The complex-level comparison identifies the two original termwise cohomology units.

The equation is \(H^n(\Gamma K)\to H^n(R^+\Gamma K)\to H^n(R\Gamma K)
=H^n(\Gamma K)\to H^n(R\Gamma K)\), with the same actual maps. -/
@[reassoc]
theorem termwiseCohomologyUnitPlus_comparison
    (K : CochainComplex.Plus (Sheaf J A)) (n : ℤ) :
    termwiseCohomologyUnitPlus J A K n ≫
      (hypercohomologyComparison J A n).hom.app (DerivedCategory.Plus.Q.obj K) =
        termwiseCohomologyUnit J A K n := by
  simpa only [termwiseCohomologyUnitPlus, termwiseCohomologyUnit,
    hypercohomologyComparison, termwiseToTotal] using
    (globalSections J A).rightDerivedComplexComparison_original_cochain_unit
      (exists_quasiIso_isKInjective J A) (totalDerivedSections J A)
      (((globalSections J A).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso (Sheaf J A) (ComplexShape.up ℤ))) K n

/-- Original cochain maps commute with the bounded termwise cohomology unit.

For \(f:K\to L\), the square uses \(H^n(\Gamma f)\) and the actual
map \(H^n(R^+\Gamma f)\); it is obtained by cancellation of the canonical
bounded-to-total comparison and its termwise-unit equality. -/
@[reassoc]
theorem termwiseCohomologyUnitPlus_naturality
    {K L : CochainComplex.Plus (Sheaf J A)} (f : K ⟶ L) (n : ℤ) :
    HomologicalComplex.homologyMap
      (((globalSections J A).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) n ≫
        termwiseCohomologyUnitPlus J A L n =
      termwiseCohomologyUnitPlus J A K n ≫
        (hypercohomologyPlus J A n).map (DerivedCategory.Plus.Q.map f) := by
  apply (cancel_mono
    ((hypercohomologyComparison J A n).hom.app (DerivedCategory.Plus.Q.obj L))).1
  rw [Category.assoc, termwiseCohomologyUnitPlus_comparison,
    termwiseCohomologyUnit_naturality, Category.assoc,
    (hypercohomologyComparison J A n).hom.naturality,
    ← Category.assoc, termwiseCohomologyUnitPlus_comparison]

end CategoryTheory.SmallSiteDerivedSections
