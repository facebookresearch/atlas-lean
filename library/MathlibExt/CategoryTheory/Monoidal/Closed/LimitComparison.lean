/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Internal Homs and chosen limits

For a closed object `D`, `ihom D` is a right adjoint, so Mathlib's
`preservesLimitIso (ihom D) F` already compares `[D, lim F]` with
`lim (F ⋙ ihom D)`. This file adds its naturality in the exponent.
-/

@[expose] public section

namespace CategoryTheory.MonoidalClosed

open Category Limits MonoidalCategory

universe w' w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {J : Type w} [Category.{w'} J]

/-- For closed `D`, `E`, a map `d : D ⟶ E`, and a diagram `F : J ⥤ C` with
`HasLimit F`, the native limit comparisons for `ihom E` and `ihom D` commute
with internal precomposition by `d`. Limits of the image diagrams are provided
by right-adjoint limit preservation, with no additional existence hypotheses. -/
@[reassoc]
theorem pre_app_comp_preservesLimitIso_hom {D E : C} [Closed D] [Closed E] (d : D ⟶ E)
    (F : J ⥤ C) [HasLimit F] :
    (pre d).app (limit F) ≫ (preservesLimitIso (ihom D) F).hom =
      (preservesLimitIso (ihom E) F).hom ≫ limMap (Functor.whiskerLeft F (pre d)) := by
  apply limit.hom_ext
  intro j
  simp only [Category.assoc, preservesLimitIso_hom_π, limMap_π, Functor.whiskerLeft_app,
    preservesLimitIso_hom_π_assoc]
  exact pre_comm_ihom_map d (limit.π F j)

end CategoryTheory.MonoidalClosed
