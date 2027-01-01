/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.KoszulComplexCoefficientExact

/-!
# Coefficient homology isomorphisms for finite Koszul families

Transport the homology of a fixed finite Koszul family along a coefficient
module isomorphism. The resulting isomorphisms preserve homology lengths.

## Main declarations

* `KoszulComplex.coefficientFamilyHomologyIso`
* `KoszulComplex.coefficientFamilyHomologyIso_length`
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace KoszulComplex

/-- An actual coefficient isomorphism transports every homology
degree of the same native family. -/
def coefficientFamilyHomologyIso {R : Type u} [CommRing R] {n : ℕ}
    (c : Fin n → R) {M N : ModuleCat.{u} R} (E : M ≅ N) (p : ℕ) :
    (familyTensorCoefficientComplex R c M).homology p ≅
      (familyTensorCoefficientComplex R c N).homology p :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) p).mapIso
    ((NatIso.mapHomologicalComplex ((coefficientTensoringLeft R).mapIso E)
      (ComplexShape.down ℕ)).app (familyComplex R c))

/-- The same native coefficient family has equal extended homology
lengths under an earned iso. -/
theorem coefficientFamilyHomologyIso_length {R : Type u} [CommRing R] {n : ℕ}
    (c : Fin n → R) {M N : ModuleCat.{u} R} (E : M ≅ N) (p : ℕ) :
    Module.length R ((familyTensorCoefficientComplex R c M).homology p) =
      Module.length R ((familyTensorCoefficientComplex R c N).homology p) :=
  (coefficientFamilyHomologyIso c E p).toLinearEquiv.length_eq

end KoszulComplex
