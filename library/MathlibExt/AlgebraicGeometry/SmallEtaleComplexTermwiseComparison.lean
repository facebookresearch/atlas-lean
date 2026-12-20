/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SmallEtaleBoundedTotalDerivedSections
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedComplexUnitComparison

/-!
# Termwise-unit compatibility for small-étale sheaf complexes

For an arbitrary bounded-below complex of abelian sheaves on the original small
étale site of a scheme, the canonical comparison from bounded to total derived
sections identifies the actual termwise-section maps. The coefficient category
is abelian sheaves, with no quasi-coherence, structure-sheaf module or affine
acyclicity condition. The geometric restriction square is a separate open proof.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry

universe u v wS wA

variable (X : Scheme.{u})
variable [HasDerivedCategory.{wS} (SmallEtaleAbSheaves.{u, v} X)]
variable [HasDerivedCategory.{wA} AddCommGrpCat.{max (u + 1) v}]

/-- The original termwise sections cohomology maps into bounded derived sections of a complex.

Its source is \(H^n(\Gamma(X,K))\), and its target is
\(H^n(R^+\Gamma(X,K))\), for every bounded-below sheaf complex \(K\). -/
def smallEtaleTermwiseCohomologyUnitPlus
    (K : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)) (n : ℤ) :
    (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K.obj).homology n ⟶
      (smallEtaleHypercohomologyPlus.{u, v, wS, wA} X n).obj
        (DerivedCategory.Plus.Q.obj K) :=
  (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{max (u + 1) v} n).inv.app _ ≫
    (DerivedCategory.homologyFunctor AddCommGrpCat.{max (u + 1) v} n).map
      ((DerivedCategory.Plus.ι (C := AddCommGrpCat.{max (u + 1) v})).map
        ((smallEtaleGlobalSections.{u, v} X).rightDerivedFunctorPlusUnit.app K))

/-- The complex-level bounded-to-total comparison identifies the original termwise maps.

The equality is \(H^n(\Gamma K)\to H^n(R^+\Gamma K)\to H^n(R\Gamma K)
=H^n(\Gamma K)\to H^n(R\Gamma K)\), on the original small étale site. -/
@[reassoc]
theorem smallEtaleTermwiseCohomologyUnitPlus_comparison
    (K : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)) (n : ℤ) :
    smallEtaleTermwiseCohomologyUnitPlus.{u, v, wS, wA} X K n ≫
      (smallEtaleHypercohomologyComparison.{u, v, wS, wA} X n).hom.app
        (DerivedCategory.Plus.Q.obj K) =
      smallEtaleTermwiseCohomologyUnit.{u, v, wS, wA} X K n := by
  simpa only [smallEtaleTermwiseCohomologyUnitPlus, smallEtaleTermwiseCohomologyUnit,
    smallEtaleHypercohomologyComparison, smallEtaleTermwiseToTotal] using
    (smallEtaleGlobalSections.{u, v} X).rightDerivedComplexComparison_original_cochain_unit
      (smallEtaleAb_exists_quasiIso_isKInjective.{u, v} X)
      (smallEtaleTotalDerivedSections.{u, v, wS, wA} X)
      (((smallEtaleGlobalSections.{u, v} X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SmallEtaleAbSheaves.{u, v} X) (ComplexShape.up ℤ))) K n

/-- Original bounded-below sheaf maps preserve the bounded termwise cohomology unit.

The naturality square uses \(H^n(\Gamma f)\) and the actual bounded
derived-section map; the proof compares with total sections by the canonical Iso. -/
@[reassoc]
theorem smallEtaleTermwiseCohomologyUnitPlus_naturality
    {K L : CochainComplex.Plus (SmallEtaleAbSheaves.{u, v} X)} (f : K ⟶ L) (n : ℤ) :
    HomologicalComplex.homologyMap
      (((smallEtaleGlobalSections.{u, v} X).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f.hom) n ≫
      smallEtaleTermwiseCohomologyUnitPlus.{u, v, wS, wA} X L n =
        smallEtaleTermwiseCohomologyUnitPlus.{u, v, wS, wA} X K n ≫
          (smallEtaleHypercohomologyPlus.{u, v, wS, wA} X n).map
            (DerivedCategory.Plus.Q.map f) := by
  apply (cancel_mono ((smallEtaleHypercohomologyComparison.{u, v, wS, wA} X n).hom.app
    (DerivedCategory.Plus.Q.obj L))).1
  rw [Category.assoc, smallEtaleTermwiseCohomologyUnitPlus_comparison,
    smallEtaleTermwiseCohomologyUnit_naturality, Category.assoc,
    (smallEtaleHypercohomologyComparison.{u, v, wS, wA} X n).hom.naturality,
    ← Category.assoc, smallEtaleTermwiseCohomologyUnitPlus_comparison]

end MathlibExt.AlgebraicGeometry
