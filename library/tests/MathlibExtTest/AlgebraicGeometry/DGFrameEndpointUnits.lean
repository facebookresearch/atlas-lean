/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGFrameEndpointUnits

/-! # The endpoint units of a DG frame on cohomology -/

open CategoryTheory Opposite HomologicalComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DGFrameCoefficientUnits
open WantedExt.AlgebraicGeometry.DGFrameCoefficientUnitsWanted
open scoped Simplicial

universe u

-- Over any commutative ring, both endpoint restrictions of a cofibrant module over the
-- one-simplex envelope have the cohomology of its common induction, in every degree.
example {k : Type u} [CommRing k] {T : DGCat k} (F : DGFrame k (oppositeCategory T))
    {N : ShuffleAlgebraFunctor k} (A : SAlg k) (B : FrameEnvelopeRetraction F (N := N) A)
    (R : RestrictionModel B.retraction.functor) (E : ExtensionModel B.retraction.functor R)
    (S : ∀ i : Fin 2, RestrictionModel (B.endpoint i).functor)
    (M : DGDerivedModules k (frameEnvelope F (N := N) A ⦋1⦌))
    (x : (frameEnvelope F (N := N) A ⦋0⦌)ᵒᵖ) (n : ℤ) :
    Nonempty ((((S 0).functor.obj M.obj).toEnrichedFunctor.obj x).homology n ≅
      (((S 1).functor.obj M.obj).toEnrichedFunctor.obj x).homology n) := by
  let I (i : Fin 2) := native_restriction_composite_identity k _ _ _ _ (B.commutes i) (S i) R
  have h (i : Fin 2) : IsIso (homologyMap
      (moduleComponent (endpointInductionUnit F A B R E S I M i) x) n) := by
    have := native_endpoint_induction_unit_quasi_isomorphism F A B R E S I M i x
    infer_instance
  have := h 0
  have := h 1
  exact ⟨asIso (homologyMap (moduleComponent (endpointInductionUnit F A B R E S I M 0) x) n) ≪≫
    (asIso (homologyMap (moduleComponent (endpointInductionUnit F A B R E S I M 1) x) n)).symm⟩
