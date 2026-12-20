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

/-- Quillen's localization theorem for coherent sheaves: let $X$ be a Noetherian scheme and $U$ an
open subscheme. Then the realization of the S-construction of coherent sheaves on $X$ whose
restriction to $U$ is zero is homotopy equivalent to the homotopy fibre, over the base point, of the
restriction map from the realization for $X$ to that for $U$, by a homotopy equivalence whose
composite with the fibre projection is homotopic to the inclusion into the realization for $X$. -/
public theorem_wanted localization (X : Scheme.{0}) [IsNoetherian X]
    (U : X.Opens) (hR : ∀ (Y : Scheme.{0}) (V : Y.Opens), RestrictionFinitePresentation Y V) :
    ∃ e : ContinuousMap.HomotopyEquiv (supportedSpace X U)
        (homotopyFiber (@restriction X U (hR X U)) (fpBase U)),
      Nonempty ((fiberProjection (@restriction X U (hR X U)) (fpBase U)).comp e.toFun |>.Homotopy
        (supportedInclusion X U).hom)

/-- Zariski descent for coherent G-theory: let $X$, $U$, $V$, $W$ be Noetherian schemes, with open
immersions $i : U \to X$ and $j : V \to X$ whose images cover $X$, and open immersions $p : W \to U$
and $q : W \to V$ forming a pullback square with $i$ and $j$. Then the realization of the
S-construction of coherent sheaves on $X$ is homotopy equivalent to the homotopy pullback of the
restriction maps along $p$ and $q$, by a homotopy equivalence whose composites with the two
projections are homotopic to restriction along $i$ and along $j$. -/
public theorem_wanted zariski_descent (X U V W : Scheme.{0})
    [IsNoetherian X] [IsNoetherian U] [IsNoetherian V] [IsNoetherian W]
    (i : U ⟶ X) (j : V ⟶ X) (p : W ⟶ U) (q : W ⟶ V)
    [IsOpenImmersion i] [IsOpenImmersion j]
    [IsOpenImmersion p] [IsOpenImmersion q]
    (square : IsPullback p q i j)
    (cover : Set.range i.base ∪ Set.range j.base = Set.univ)
    (hO : ∀ {Y V : Scheme.{0}} (k : V ⟶ Y) [IsOpenImmersion k],
      OpenRestrictionFinitePresentation k) :
    ∃ e : ContinuousMap.HomotopyEquiv (gSpace X)
        (homotopyPullback (@openRestriction _ _ p _ (hO p)) (@openRestriction _ _ q _ (hO q))),
      Nonempty ((pullbackFirst (@openRestriction _ _ p _ (hO p))
          (@openRestriction _ _ q _ (hO q))).comp e.toFun |>.Homotopy
        (@openRestriction _ _ i _ (hO i)).hom) ∧
      Nonempty ((pullbackSecond (@openRestriction _ _ p _ (hO p))
          (@openRestriction _ _ q _ (hO q))).comp e.toFun |>.Homotopy
        (@openRestriction _ _ j _ (hO j)).hom)

end WantedExt.AlgebraicGeometry.CoherentHigherGTheoryWanted
