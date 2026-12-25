/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CharacterLineRealization

/-!
# Tests for the character line of a prescribed module
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry
open AlgebraicWeightBundleModels AlgebraicEquivariantChowModels EquivariantCharacterLineModels
open LinearizedLineBundles WantedExt.AlgebraicGeometry.EquivariantCharacterSources

variable {X : Over base} [ModObj Gm X] (Q : EquivariantSource X) (chi : Character Gm)
  (M : CharacterModule Q chi)

example : (actual_character_line Q chi M).val.sections = M :=
  (actual_character_line Q chi M).property

example : (actual_character_line Q chi M).val.bundle.module.val = M.module := by
  rw [(actual_character_line Q chi M).val.module_eq, (actual_character_line Q chi M).property]

example : (actual_character_line Q chi M).val.bundle.rank = 1 :=
  (actual_character_line Q chi M).val.rank
