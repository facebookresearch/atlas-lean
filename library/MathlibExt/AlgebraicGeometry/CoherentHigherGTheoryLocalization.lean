/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentGTheory
public import MathlibExt.AlgebraicGeometry.CoherentRestrictionLocalization
public import MathlibExt.AlgebraicGeometry.WaldhausenLocalization

/-!
# Quillen's localization theorem for the coherent S-construction

Suppose that the restriction of sheaves of modules to open subschemes is additive and exact and
preserves finite presentation, in the sense of `RestrictionFinitePresentation`. For a Noetherian
scheme `X` and an open subscheme `U`, the realization of the S-construction of the coherent sheaves
on `X` whose restriction to `U` is zero is homotopy equivalent to the homotopy fibre, over the base
point, of the restriction map between the realizations of the S-constructions of the coherent
sheaves on `X` and on `U`, compatibly up to homotopy with the maps to the realization for `X`.

Sources: Quillen, *Higher algebraic K-theory I* (1973), §5, localization;
Waldhausen, *Algebraic K-theory of spaces* (1985), §1.3.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.CoherentHigherGTheoryWanted

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentGTheory
open MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
open MathlibExt.ArtinRees

/-- The coherent sheaves killed by restriction to `U` are the coherent sheaves supported away from
`U`. -/
private lemma killed_eq_supported (X : Scheme.{0}) (U : X.Opens) :
    killed (finitelyPresented X) (Scheme.Modules.restrictFunctor U.ι) = supported X U := by
  funext F
  refine propext ⟨?_, ?_⟩
  · rintro (h | ⟨h | h, h'⟩)
    exacts [Or.inl h, Or.inl h, Or.inr ⟨h, h'⟩]
  · rintro (h | ⟨h, h'⟩)
    exacts [Or.inl h, Or.inr ⟨Or.inr h, h'⟩]

/-- Quillen's localization theorem for coherent sheaves: let $X$ be a Noetherian scheme and $U$ an
open subscheme. Then the realization of the S-construction of coherent sheaves on $X$ whose
restriction to $U$ is zero is homotopy equivalent to the homotopy fibre, over the base point, of the
restriction map from the realization for $X$ to that for $U$, by a homotopy equivalence whose
composite with the fibre projection is homotopic to the inclusion into the realization for $X$. -/
theorem localization (X : Scheme.{0}) [IsNoetherian X]
    (U : X.Opens) (hR : ∀ (Y : Scheme.{0}) (V : Y.Opens), RestrictionFinitePresentation Y V) :
    ∃ e : ContinuousMap.HomotopyEquiv (supportedSpace X U)
        (homotopyFiber (@restriction X U (hR X U)) (fpBase U)),
      Nonempty ((fiberProjection (@restriction X U (hR X U)) (fpBase U)).comp e.toFun |>.Homotopy
        (supportedInclusion X U).hom) := by
  have := hR X U
  have key : ∀ (S : ObjectProperty X.Modules)
      (_ : S = killed (finitelyPresented X) (Scheme.Modules.restrictFunctor U.ι))
      (hS : ∀ x, S x → finitelyPresented X x),
      ∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj (diagonal S))
          (homotopyFiber (restriction X U) (fpBase U)),
        Nonempty (((fiberProjection (restriction X U) (fpBase U)).comp e.toFun).Homotopy
          (SSet.toTop.map (mapDiagonal S (finitelyPresented X) (𝟭 X.Modules) hS)).hom) := by
    rintro S rfl hS
    exact exists_homotopyEquiv_pathFiber _ _ _ _ _
      (Scheme.Modules.isArtinReesLocalization_restrictFunctor U)
  exact key _ (killed_eq_supported X U).symm (supported_finitelyPresented X U)

end WantedExt.AlgebraicGeometry.CoherentHigherGTheoryWanted
