/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.QuasimapAssociatedUnstable

open CategoryTheory Limits CartesianMonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry GroupTorsorGeometry QuasimapBasepointDefects
open WantedExt.AlgebraicGeometry.QuasimapNativeSourcesWanted

variable {G W : Over (Spec (.of ℂ))} [GrpObj G] [ModObj G W] [IsAffine W.left]
    {L : CharacterPolarization G W} {T : Over (Spec (.of ℂ))}
    (P : QuotientObject G W T) (B : AssociatedBundle G W P)

noncomputable section

-- No affineness of G, finite generation or quasi-compactness of the quotient is assumed.
example : AssociatedUnstable L P B := nativeAssociatedUnstable P B

example : IsClosedImmersion (nativeAssociatedUnstable (L := L) P B).inclusion := inferInstance

-- The inverse comparison also lies over the product, not merely over the base.
example : (nativeAssociatedUnstable (L := L) P B).quotientPullback.inv ≫
    pullback.snd (nativeAssociatedUnstable (L := L) P B).inclusion B.quotient.left =
    pullback.snd (unstableInclusion L) (snd P.torsor.total W).left := by
  rw [← (nativeAssociatedUnstable (L := L) P B).normalized, Iso.inv_hom_id_assoc]
