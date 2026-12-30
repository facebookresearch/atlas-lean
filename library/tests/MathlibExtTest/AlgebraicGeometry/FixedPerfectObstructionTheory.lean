/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FixedPerfectObstructionTheory

/-!
# The obstruction theory of a fixed component, in use

The induced map on a fixed component supplies the properties that a derived perfect obstruction
theory asks for, and the theory built from it keeps the computed source and the computed map.
-/

set_option autoImplicit false

namespace MathlibExtTest.AlgebraicGeometry.FixedPerfectObstructionTheory

open _root_.CategoryTheory _root_.CategoryTheory.MonObj _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open IntegralChowChernModels AlgebraicWeightBundleModels TorusFixedSchemeModels
open GlobalObstructionMorphisms GlobalPerfectObstructionTheory
open DerivedTwoTermObstructionModels FixedDerivedObstructionMaps
open EquivariantPerfectObstructionTheoryModels VirtualLocalizationModels
open WantedExt.AlgebraicGeometry.VirtualLocalizationSources (induced_fixed_pot_properties)

attribute [local instance] HasDerivedCategory.standard

section

variable (X : SchemeData) [ModObj Gm X.scheme] (E : EquivariantPOT X.scheme)
  (ambient : EquivariantSmoothEmbedding X.scheme) (S : FixedSchemeModel Gm X.scheme)
  (Z : FixedComponent Gm X.scheme S)
  (W : FixedTerms E.terms (Z.toAmbient Gm X.scheme) (componentFixed Z))
  (B : FixedBundleData E.terms (Z.toAmbient Gm X.scheme) (componentFixed Z) W)
  (P : FixedObstructionData E.terms (Z.toAmbient Gm X.scheme) (componentFixed Z) W B)

-- The two homology conditions concern the computed map `P.map`, in degrees `0` and `-1`.
example : IsIso ((DerivedCategory.homologyFunctor _ 0).map P.map) :=
  (induced_fixed_pot_properties X E ambient S Z W B P).1.1

example : Epi ((DerivedCategory.homologyFunctor _ (-1)).map P.map) :=
  (induced_fixed_pot_properties X E ambient S Z W B P).1.2

-- The component carries a derived perfect obstruction theory whose map is the computed one.
example : ∃ T : DerivedPOT Z.data.scheme,
    T.model = fixedModel E.terms (Z.toAmbient Gm X.scheme) (componentFixed Z) W B ∧
      T.cotangent = P.cotangent ∧ HEq T.map P.map :=
  ⟨fixedDerivedPOT E _ _ W B P (induced_fixed_pot_properties X E ambient S Z W B P),
    rfl, rfl, HEq.rfl⟩

-- The kernel of the map on `H⁰` vanishes, so no class of the fixed source dies there.
example : Mono ((DerivedCategory.homologyFunctor _ 0).map P.map) := by
  have := (induced_fixed_pot_properties X E ambient S Z W B P).1.1
  infer_instance

end

end MathlibExtTest.AlgebraicGeometry.FixedPerfectObstructionTheory
