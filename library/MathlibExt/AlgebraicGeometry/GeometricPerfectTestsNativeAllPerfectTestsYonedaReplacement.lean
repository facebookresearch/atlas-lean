/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.ProjectiveReplacement
public import MathlibExt.AlgebraicGeometry.GeometricPerfectTests.YonedaOfPointwise

/-!
# The projective diagram for native perfect-test Yoneda modules

For the supplied restriction model and cofibrant replacement of the quasi-coherent DG category,
we construct a diagram of projectively cofibrant modules augmented to the restricted Yoneda
functor on all native perfect tests. Each augmentation component is a trivial fibration.

## References

- [D. G. Quillen, *Homotopical Algebra* (Chapter II)][Quillen1967] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.GeometricPerfectTestsWanted

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.EtaleSpacePresentations
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations
open MathlibExt.AlgebraicGeometry.SpaceGeometricDGHomSources
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectDGYonedaModels

universe u

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
  (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (R : ChartRestrictionSystem O)
  (D : ProperSpaceSituation.{u}) (T : AffineProperFamily D)
  (S : ScalarLinearitySource T.ring (affineProperProjection D T))

variable (U : RestrictionModel (perfectIntoQCoh O L J R S))
  (Q : CofibrantReplacement (qcohDGCategory O L J R S))

/-- Construct one augmented projective diagram over the entire actual perfect-test DG action. -/
@[nolint defsWithUnderscore]
def native_all_perfect_tests_yoneda_replacement :
  YonedaReplacementDiagram O L J R S U Q :=
  yonedaReplacementDiagramOfPointwise O L J R D T S U Q fun x ↦
    MathlibExt.CategoryTheory.DGModuleCells.projectiveReplacement
      ((augmentedRestrictedYoneda O L J R S U Q).obj x)

end WantedExt.AlgebraicGeometry.GeometricPerfectTestsWanted
