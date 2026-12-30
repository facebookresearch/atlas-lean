/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.GlobalUnit
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.GlobalProduct
public import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.GlobalTransitions

/-!
# The cartesian extension across the groupification

For a Deligne–Faltings structure on a sheaf of commutative monoids on the small étale site of a
scheme, the chartwise groupified line functors form a cartesian family compatible with the
original positive lines.
-/
@[expose] public noncomputable section
open CategoryTheory Opposite Algebra AlgebraicGeometry
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries AlgebraicLineBundleFamilies
open LineBundleTaskContracts NativeTensorComparisons DeligneFaltingsCategories
open DeligneFaltingsSheaves ParabolicSheafCategories
universe u
namespace FractionDescent
variable {X : Scheme.{u}} {A : DeligneFaltingsSheaves.MonoidSheaf X} (E : Structure A)

/-- Assemble the chartwise fraction lines with their coherent étale reindexing isomorphisms. -/
def groupified : GroupifiedDF E where
  chart U := chart (E.chart U)
  reindex := chosenReindex E
  positive := homPositive E
  unit := unitComparison E
  multiplication {U V} f p q := by
    have law := cartesianProductLaw E (U := U) (V := V) f p q
    dsimp only [chart] at law ⊢
    with_reducible exact law
  identity := cartesianIdentityLaw E
  composition := cartesianCompositionLaw E

end FractionDescent
end
