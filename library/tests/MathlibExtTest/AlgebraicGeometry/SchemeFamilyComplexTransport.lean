/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SchemeFamilyComplexTransport

/-!
# Preservation in the scheme family

Test the two conditions of the source property separately along an
arbitrary arrow of tests over the same base.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ProperComplexFamilySources

universe u

variable (O : ∀ S : Scheme.{u}, EtaleStructureSource S) (L : EtalePullbackSystem O)
  (J : ∀ A : CommRingCat.{u}, AffineEtaleModuleSource O A)
  (D : ProperComplexesSituation.{u}) (T T' : FamilyTest D) (h : T ⟶ T')
  (E : EtaleDerived O (familySpace D T')) (hE : ComplexesProperty L J D T' E)

include hE in
example : IsRelativelyPerfect L J D T
    ((etaleDerivedPullback (L.derived (familyMap h))).obj E) :=
  ((native_scheme_complexes_pullback_preserves O L J D T T' h).preserves E hE).1

include hE in
example : HasNoNegativeFibreExt L D T
    ((etaleDerivedPullback (L.derived (familyMap h))).obj E) :=
  ((native_scheme_complexes_pullback_preserves O L J D T T' h).preserves E hE).2
