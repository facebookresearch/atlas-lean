/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels

/-!
# Simplicial and Grothendieck functors for étale coefficients

Given a ring `Λ`, a scheme `X`, and a DG/ordinary comparison for its coefficient complexes,
the first request asks for the functor sending cochain maps to vertices of the simplicial
enrichment.

The second asks for the inclusion of the coefficient fibre over a quasi-compact, quasi-separated
scheme in the Grothendieck category. It assumes sheafification of `Λ`-module presheaves on every
small étale site, pullback data for every scheme morphism, unit data for every scheme, and a
coefficient pseudofunctor compatible with those data.
-/

set_option autoImplicit false
@[expose] public section

namespace MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GeneralArcCoverModels GeneralEtaleCoefficientModels GeneralEtalePullbackCoherence

/-- The actual native unit/cochain maps assemble into the whole ordinary source functor. -/
def_wanted native_coefficient_simplicial_functor (Λ : Type) [Ring Λ] (X : Scheme.{0})
    (N : CoefficientDGOrdinarySource Λ X) : CoefficientSimplicialFunctorSource Λ X N

/-- The native pseudofunctor unit/transport dictionary assembles into the original whole fibre-entry functor. -/
def_wanted native_coefficient_fibre_entry (Λ : Type) [Ring Λ]
    [∀ Y : Scheme.{0}, HasSheafify Y.smallEtaleTopology (ModuleCat.{1} Λ)]
    (S : ∀ {Y Z : Scheme.{0}} (f : Y ⟶ Z), EtalePullbackSource Λ f)
    (U : ∀ Y : Scheme.{0}, EtaleComplexesPullbackCoherence.EtaleBaseChangeUnitSource Y)
    (C : CoefficientPseudofunctorSource Λ S U) (X : QcqsScheme) :
  CoefficientFibreEntrySource Λ S U C X

end MathlibExt.AlgebraicGeometry.NativeEtaleCoefficientSourceModels
