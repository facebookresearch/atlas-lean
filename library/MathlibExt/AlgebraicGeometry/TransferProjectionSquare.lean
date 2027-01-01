/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

/-!
# The pullback square for composing finite correspondences

Pasting the intersection square, the two base changes of the supports, and the
ambient product square identifies the intersection with the pullback over the
middle scheme.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels

variable {k : Type} [Field k] {U X Y : SmoothScheme k} (g : Generator U X) (h : Generator X Y)

/-- For composable generators on smooth separated finite type schemes over a field in
`Type`, the maps from the intersection to their chosen presentations form a pullback
over the middle scheme by `IsPullback.paste_horiz` and `IsPullback.paste_vert`. -/
theorem composition_isPullback : IsPullback
    (pullback.fst (leftInclusion g) (rightInclusion h) ≫ pullback.fst _ _)
    (pullback.snd (leftInclusion g) (rightInclusion h) ≫ pullback.fst _ _)
    (g.presentation.inclusion ≫ pullback.snd U.scheme.hom X.scheme.hom)
    (h.presentation.inclusion ≫ pullback.fst X.scheme.hom Y.scheme.hom) := by
  let a := pullback.snd U.scheme.hom X.scheme.hom
  let b := pullback.fst X.scheme.hom Y.scheme.hom
  have l := IsPullback.of_hasPullback g.presentation.inclusion (pullback.fst a b)
  have r := IsPullback.of_hasPullback h.presentation.inclusion (pullback.snd a b)
  exact ((IsPullback.of_hasPullback (leftInclusion g) (rightInclusion h)).paste_horiz
    l).paste_vert (r.flip.paste_horiz (.of_hasPullback a b))

/-- For composable generators on smooth separated finite type schemes over a field in
`Type`, the intersection is noetherian. By `composition_isPullback` the projection to
the first chosen presentation is finite. -/
theorem composition_isNoetherian : IsNoetherian (compositionScheme g h) := by
  let p := pullback.fst (leftInclusion g) (rightInclusion h) ≫ pullback.fst _ _
  have : IsFinite p := MorphismProperty.of_isPullback (P := @IsFinite)
    (composition_isPullback g h).flip h.presentation.finite
  have hc := QuasiCompact.compactSpace_of_compactSpace p
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian p, __ := hc }

end MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
