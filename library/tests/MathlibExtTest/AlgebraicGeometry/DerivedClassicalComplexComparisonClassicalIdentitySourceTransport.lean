/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalIdentitySourceTransport
import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalIdentitySourceTransportEquivalence
import MathlibExt.AlgebraicGeometry.PerfectComplexNegativeFibreExt

/-!
# Corollaries of classical identity source transport

Transport is an equivalence for every algebra without further hypotheses, and the vanishing of
negative self-extensions extends from field fibres to base changes to arbitrary algebras.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.NativeIdentityComplexesStack
open MathlibExt.AlgebraicGeometry.PerfectComplexNegativeFibreExt

namespace MathlibExtTest.AlgebraicGeometry
namespace DerivedClassicalComplexComparisonClassicalIdentitySourceTransport

universe u

variable (k : Type u) [CommRing k] (O : ∀ X : Scheme.{u}, EtaleStructureSource X)
  (L : EtalePullbackSystem O) (A : CommAlgCat.{u} k)
  (J : AffineEtaleModuleSource O (ordinaryRing A))

private theorem transport_isEquivalence :
    (identityComplexesTransport (classical_identity_source_transport k O L A J)).IsEquivalence :=
  classical_identity_source_transport_equivalence k O L A J _

/-- The base change `B` need not be a field. -/
private theorem subsingleton_baseChange (E : ComplexesFibre L J) (B : CommAlgCat.{u} k) (f : A ⟶ B)
    (i : ℤ) (hi : i < 0) :
    let F := (etaleDerivedPullback (L.derived (identityBaseChangeMap f))).obj
      ((etaleDerivedPullback (L.derived (identityProjection A))).obj E.of.obj)
    Subsingleton (F ⟶ F⟦i⟧) :=
  subsingleton_derivedPullback_of_hasNoNegativeFibreExt E.of.property.1 E.of.property.2 _ _ i hi

end DerivedClassicalComplexComparisonClassicalIdentitySourceTransport
end MathlibExtTest.AlgebraicGeometry
