/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeIdentityComplexesStack
import MathlibExt.AlgebraicGeometry.PerfectComplexNegativeFibreExt

/-!
# Classical identity source transport

The derived inverse image along the projection from the identity base change sends every perfect
object without negative self-extensions on the field fibres of an affine scheme to a relatively
perfect object of the native identity situation without negative self-extensions on its fibres.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open MathlibExt.AlgebraicGeometry.NativeIdentityComplexesStack
open MathlibExt.AlgebraicGeometry.PerfectComplexNegativeFibreExt

universe u

/-- Adapt the actual source projection, including every literal X_y to X_A field comparison. -/
public theorem classical_identity_source_transport (k : Type u) [CommRing k]
    (O : ∀ X : Scheme.{u}, EtaleStructureSource X) (L : EtalePullbackSystem O)
    (A : CommAlgCat.{u} k) (J : AffineEtaleModuleSource O (ordinaryRing A)) :
  IdentityComplexesTransportSource L A J where
  preserves _ h := ⟨h.1.imp fun _ ⟨e⟩ => ⟨(etaleDerivedPullback (L.derived _)).mapIso e⟩,
    fun _ _ _ i hi => subsingleton_derivedPullback_of_hasNoNegativeFibreExt h.1 h.2 _ _ i hi⟩
