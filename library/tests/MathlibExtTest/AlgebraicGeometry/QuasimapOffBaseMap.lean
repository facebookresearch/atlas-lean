/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.QuasimapOffBaseMap

/-!
# Compatibility checks for the off-base map

Given the associated unstable subscheme `U` and a stable GIT target `Q` with
`Q.stable_complement`, the torsor comparison recovers the original map to `W` off the
base locus. Using `Q.projection_normalized`, the second check identifies the composite to
Proj with the torsor projection followed by the off-base map. Both checks are equalities of
scheme morphisms.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.QuasimapOffBaseMap

open MathlibExt.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry GroupTorsorGeometry QuasimapAssociatedFamilies
open QuasimapBasepointDefects QuasimapInvariantAlgebras QuasimapRegularizationModels
open WantedExt.AlgebraicGeometry.QuasimapNativeSourcesWanted

variable {G W : Over (Spec (.of ℂ))} [GrpObj G] [ModObj G W] [IsAffine W.left]
    {L : CharacterPolarization G W} [InvariantAlgebraModel G W L] {n g : ℕ}
    {T : Over (Spec (.of ℂ))} (F : Family G W n g T) (B : AssociatedFamily F)
    (U : AssociatedUnstable L F.quotient B) (Q : StableGITTarget G W L)

example : let O := nativeOffBaseMap F B U Q
    O.comparison.iso.hom.left ≫ (O.target.original G).left ≫ Q.total.hom.left ≫ Q.stable.ι =
      (O.source.original G).left ≫ F.quotient.map.left := by
  intro O
  exact congrArg Over.Hom.left O.comparison.target

example : let O := nativeOffBaseMap F B U Q
    O.comparison.iso.hom.left ≫ (O.target.original G).left ≫ Q.total.hom.left ≫
      gitOrbitMap G W L Q.stable Q.irrelevant_covers = O.source.torsor.projection.left ≫
        O.map.left := by
  intro O
  let a : O.source.torsor.total ⟶ O.target.torsor.total := O.comparison.iso.hom
  let b := O.target.original G
  have hp : a ≫ O.target.torsor.projection = O.source.torsor.projection := O.comparison.over
  have h : a ≫ b ≫ Q.point.torsor.projection = O.source.torsor.projection ≫ O.map := by
    rw [show b ≫ Q.point.torsor.projection = _ from O.target.square G, ← Category.assoc, hp]
  exact (congrArg (fun t ↦ a.left ≫ b.left ≫ t) Q.projection_normalized.symm).trans
    (congrArg Over.Hom.left h)

end MathlibExtTest.AlgebraicGeometry.QuasimapOffBaseMap
