/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualDerivedIndProperImage.SmallSupport

open CategoryTheory CategoryTheory.Limits Cardinal
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafResolutions

variable {k : Type} [Field k] {X : TopCat.{0}} [CompactSheafSource k X]

example : ∃ (B : Type) (_ : SmallCategory B) (_ : Abelian B) (b : B ⥤ CompactSheaf k X),
    b.Full ∧ b.Faithful ∧ PreservesFiniteLimits b ∧ PreservesFiniteColimits b ∧
    b.essImage = limited k X ℵ₀ :=
  exists_small_model k X le_rfl

example {F G : CompactSheaf k X} (f : F ⟶ G) [Epi f] : Epi f.hom := by
  have := (compact_exact k X).2
  exact (IsCompactSupported k X).ι.map_epi f
