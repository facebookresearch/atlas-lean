/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.NativePerfMappingComparison

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open scoped Simplicial

universe u

variable {k : Type u} [CommRing k] {T : DGCat k} (R : DGFrame k T)

example (E : LargeDGCategory k) : HasLiftingProperty ∂Δ[0].ι
    (dgMappingMap R (EnrichedFunctor.id (Cochains k) E)) := by
  exact dgMappingMap_rlp_monomorphisms R _ EnrichedFunctor.isQuasiFullyFaithful_id
    Function.surjective_id (fun _ _ _ => Function.surjective_id) _ (by
      change Mono _
      infer_instance)

open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies

-- The comparison uses the given realization, including its action on higher simplices.
example (R : DGFrame k (oppositeCategory T)) (N : ShuffleAlgebraFunctor k)
    (S : AffineScalarSystem N) (P : StrictPerfectSystem N S) (A : SAlg k) :
    WeakEquivalence (dgMappingMap R (P.realization A)) :=
  dg_moduli_native_perfect_comparison k T R N S P A
