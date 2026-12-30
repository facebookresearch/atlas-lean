/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.VanishingIdeal

/-!
# The scheme theoretic image of a reduced scheme

For a morphism of schemes `f : X ⟶ Y`, the scheme theoretic image `f.image` is the closed
subscheme of `Y` cut out by the kernel ideal sheaf `f.ker` (for quasi-compact `f`, the kernel of
`𝒪_Y → f_* 𝒪_X`). When `X` is reduced, this kernel is the ideal sheaf of functions vanishing on
the closure of the image of `f`, so the scheme theoretic image is the reduced induced closed
subscheme on that closure. With `X` reduced, no quasi-compactness is needed; the quasi-compact case
is a special case. Without a reduced source, the description of the underlying set needs `f`
quasi-compact.

## Main results

* `AlgebraicGeometry.Scheme.Hom.range_imageι`: for quasi-compact `f`, the underlying set of the
  scheme theoretic image is the closure of the image of `f`.
* `AlgebraicGeometry.Scheme.Hom.ker_eq_vanishingIdeal_of_isReduced`: for any `f` with reduced
  source, `f.ker` is the vanishing ideal of the closure of the image of `f`.
* `AlgebraicGeometry.Scheme.Hom.isReduced_image`: the scheme theoretic image of a morphism with
  reduced source is reduced.
* `AlgebraicGeometry.Scheme.Hom.isReduced_image_and_range_imageι_and_ker_eq_vanishingIdeal`: the
  three statements together, for any morphism with reduced source.

## References

* The Stacks Project, Lemma 29.6.1 (Tag 01R6), the scheme theoretic image; Lemma 29.6.3
  (Tag 01R8), (1), (2) and (4), its ideal sheaf for a quasi-compact morphism and the density of the
  image; Lemma 29.6.7 (Tag 056B), the scheme theoretic image of a reduced scheme is the reduced
  induced scheme structure on the closure of the image (no quasi-compactness is assumed there).
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- For a quasi-compact morphism of schemes `f : X ⟶ Y`, the underlying set of the scheme theoretic
image of `f` is the closure of the image of `f` (The Stacks Project, Lemma 29.6.3 (Tag 01R8), (2)
and (4)). -/
theorem range_imageι [QuasiCompact f] : Set.range f.imageι = closure (Set.range f) := by
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι, f.support_ker]

/-- The kernel of a morphism of schemes `f : X ⟶ Y` with reduced source is the ideal sheaf of
functions vanishing on the closure of the image of `f`. No quasi-compactness is assumed; the
quasi-compact case is a special case. -/
theorem ker_eq_vanishingIdeal_of_isReduced [IsReduced X] :
    f.ker = Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range f), isClosed_closure⟩ := by
  refine le_antisymm ?_ ?_
  · refine Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp fun x hx ↦ ?_
    exact closure_minimal f.range_subset_ker_support f.ker.support.isClosed hx
  · exact Scheme.IdealSheafData.vanishingIdeal_le_ker _ f subset_closure

/-- The scheme theoretic image of a morphism of schemes with reduced source is reduced. No
quasi-compactness is assumed; the quasi-compact case is a special case. -/
instance isReduced_image [IsReduced X] : IsReduced f.image := by
  change IsReduced f.ker.subscheme
  rw [f.ker_eq_vanishingIdeal_of_isReduced]
  exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _

/-- **The scheme theoretic image of a reduced scheme.** Let `f : X ⟶ Y` be a morphism of schemes
with `X` reduced, and let `f.image` be its scheme theoretic image, the closed subscheme of `Y` cut
out by the kernel ideal sheaf `f.ker`. Then `f.image` is reduced, its underlying set (the range of
the closed immersion `f.imageι`) is the closure of the image of `f`, and `f.ker` is the ideal sheaf
of functions vanishing on that closure: `f.image` is the reduced induced closed subscheme on the
closure of the image of `f`. No quasi-compactness is assumed: the underlying set follows from the
description of `f.ker`.

The Stacks Project, Lemma 29.6.7 (Tag 056B), with Lemma 29.6.1 (Tag 01R6) for the scheme theoretic
image. The case of a quasi-compact `f`, where `f.ker` is the kernel of `𝒪_Y → f_* 𝒪_X` and
Lemma 29.6.3 (Tag 01R8), (1), (2) and (4), also describes its ideal sheaf and underlying set, is a
special case. -/
theorem isReduced_image_and_range_imageι_and_ker_eq_vanishingIdeal [IsReduced X] :
    IsReduced f.image ∧ Set.range f.imageι = closure (Set.range f) ∧
      f.ker = Scheme.IdealSheafData.vanishingIdeal ⟨closure (Set.range f), isClosed_closure⟩ := by
  refine ⟨f.isReduced_image, ?_, f.ker_eq_vanishingIdeal_of_isReduced⟩
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι,
    f.ker_eq_vanishingIdeal_of_isReduced, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

end AlgebraicGeometry.Scheme.Hom
