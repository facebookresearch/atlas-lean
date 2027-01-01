/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
import MathlibExt.AlgebraicGeometry.SpaceFamilyComplexTransport

/-!
# Pullback of complexes along a change of coefficients

Let `X → Y` be a proper flat finitely presented morphism of algebraic spaces, and let `Spec R` be
an affine scheme over `Y`. A homomorphism `f : A ⟶ A'` of commutative `R`-algebras induces a map
`X_f : X_{A'} ⟶ X_A` between the base changes of `X` to `Spec A'` and `Spec A`. If a complex on
`X_A` is relatively perfect over `Spec A` and has no negative self-extensions on the fibre over
any field-valued point of `Spec A`, then its derived pullback along `X_f` has the same two
properties over `Spec A'`.

The theorem assumes that the structure presheaves on the small étale sites of schemes and
algebraic spaces are sheaves. On the algebraic-space sites it also assumes that sheafification
of presheaves of abelian groups exists and inverts exactly the locally bijective morphisms.
The derived pullbacks, affine module functors and chart restrictions are supplied by
`EtalePullbackSystem`, `PullbackSystem`, `AffineEtaleModuleSource` and
`ChartRestrictionSystem`, with their prescribed compatibility conditions.

## References

* [B. Toën and M. Vaquié, *Moduli of objects in dg-categories* (Section 3.5, pp. 59--61, and
  Remark 3.30(2))][toenVaquie0503269v5] (not read; unverified).
* [The Stacks Project Authors, *The Stacks Project* (Tags 03G8, 06YY, 0DLD and
  0DLE)][stacks-project] (not read; unverified).
-/

open AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AlgebraicSpaceComplexSourceSites
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.GeometricPerfectTestModels
open MathlibExt.AlgebraicGeometry.ProperGeometricCoefficientFamilies
open MathlibExt.AlgebraicGeometry.ProperSpaceComplexFamilies
open MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations

universe u

namespace WantedExt.AlgebraicGeometry.ProperOrdinaryRealizationWanted

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) [SourceTheory.{u}]
    (L : EtalePullbackSystem O) (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
    (C : ChartRestrictionSystem O) (D : ProperSpaceSituation.{u}) (B : AffineProperFamily D)
    (Q : PullbackSystem.{u})

/-- Relative perfection and universal negative field Ext are preserved by the actual native X_f derived inverse image. -/
public theorem native_complexes_coefficient_pullback {A A' : CommAlgCat.{u} B.ring} (f : A ⟶ A') :
    MathlibExt.AlgebraicGeometry.SpaceComplexAffinePresentations.ComplexesPullbackSource Q L J C
      (coefficientArrow D B f) :=
  native_space_complexes_pullback_preserves O Q L J C D _ _ (coefficientArrow D B f)

end WantedExt.AlgebraicGeometry.ProperOrdinaryRealizationWanted
