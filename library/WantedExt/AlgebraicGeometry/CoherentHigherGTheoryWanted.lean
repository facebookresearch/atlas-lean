/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.CoherentGTheory

/-!
# Localization and Zariski descent for the actual coherent S-construction

The spaces and all maps in these requests are geometric realizations of
actual short-exact flags of finitely presented sheaves, which are the coherent
sheaves on the Noetherian schemes of the requests. Support means that the actual sheaf
restriction is zero; it is not a supported-vector-bundle subcategory.
The fibre and pullback are subspaces of continuous paths with the displayed
endpoints, and the comparison maps are normalized by their projections.

Generic Grothendieck groups, symmetric spectra and Karoubi constructions
already occur in the public sources. These requests concern the higher
coherent-theory localization and descent for the concrete S-construction
carrier here. No higher-dimensional GRR or completed spectrum system is
claimed by this packet.

Sources: Quillen, *Higher algebraic K-theory I* (1973), §5, localization;
Waldhausen, *Algebraic K-theory of spaces* (1985), §1.3. Existing generic
point-set spectra:
https://github.com/TauCetiProject/TauCeti/blob/62bbc0596dc3539d488232e4e924a338548ea0a9/TauCeti/AlgebraicTopology/Spectra/SymmetricSpectrum.lean
Existing Grothendieck groups:
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/CategoryTheory/Abelian/GrothendieckGroup.lean
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.CoherentHigherGTheoryWanted

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentGTheory

/-- Restriction of `𝒪_X`-modules to an open subscheme is additive and exact, and it
sends finitely presented sheaves to finitely presented sheaves. -/
public instance_wanted restrictionFinitePresentation (X : Scheme.{0}) (U : X.Opens) :
    RestrictionFinitePresentation X U

/-- The same exactness and finite-presentation preservation for restriction along an open
immersion. -/
public instance_wanted openRestrictionFinitePresentation {X U : Scheme.{0}} (i : U ⟶ X)
    [IsOpenImmersion i] : OpenRestrictionFinitePresentation i


end WantedExt.AlgebraicGeometry.CoherentHigherGTheoryWanted
