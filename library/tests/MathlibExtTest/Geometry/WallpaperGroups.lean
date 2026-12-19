/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.WallpaperGroups
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Invariants
import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Models

/-!
# Tests for the classification of wallpaper groups

The count of plane crystallographic groups, the 17 models, their translations, a model realized by
isometries, and the separation of two models with the same point group.
-/

namespace MathlibExtTest.Geometry.WallpaperGroups

open MathlibExt.Geometry.CrystallographicShared MathlibExt.Geometry.Wallpaper

-- There are exactly 17 crystallographic groups of the plane up to affine equivalence.
open MathlibExt.Geometry.WallpaperGroupsWanted.Geometry.WallpaperGroupsProblem in
example : crystallographicCount 2 = 17 :=
  there_are_17_wallpaper_groups

-- The 17 types of the classification.
example : Fintype.card WallpaperType = 17 :=
  WallpaperType.card_eq

-- The translations of every integral model, here `pgg`, are exactly the integer vectors.
example (v : E 2) :
    AffineEquiv.constVAdd ℝ (E 2) v ∈ WallpaperType.pgg.intModel ↔ v ∈ intLattice :=
  (WallpaperType.isIntegralGroup_intModel _).constVAdd_mem_iff v

-- `p6m` is realized by a crystallographic group of isometries.
example : ∃ G : Subgroup (EuclideanIsom 2), IsCrystallographicGroup G ∧
    AffConj (toAff G) WallpaperType.p6m.intModel :=
  WallpaperType.exists_isCrystallographicGroup_affConj _

-- `p4m` and `p4g` share their point group but are not affinely conjugate.
example : ¬AffConj WallpaperType.p4m.intModel WallpaperType.p4g.intModel := fun h ↦
  absurd (WallpaperType.eq_of_affConj_intModel h) (by decide)

end MathlibExtTest.Geometry.WallpaperGroups
