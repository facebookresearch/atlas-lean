/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MultiplicativeGroupIntegerCharacter

open AlgebraicGeometry CategoryTheory MathlibExt.AlgebraicGeometry.AlgebraicWeightBundleModels
open MathlibExt.AlgebraicGeometry.EquivariantCharacterSources (gmUnit_zpow_injective)

-- Test the injectivity API on powers viewed as global sections, not just as units.
example {m n : ℤ} :
    (((gmUnit ^ m : Γ(Gm.left, ⊤)ˣ) : Γ(Gm.left, ⊤)) =
      ((gmUnit ^ n : Γ(Gm.left, ⊤)ˣ) : Γ(Gm.left, ⊤))) ↔ m = n :=
  gmUnit_zpow_injective.eq_iff

-- Check the public constructor at the exact dependent type of the original request.
noncomputable example : (chi : Character Gm) → IntegerCharacter chi :=
  MathlibExt.AlgebraicGeometry.EquivariantCharacterSources.actual_integer_character

private noncomputable def idCharacter : Character Gm := { map := 𝟙 Gm }

-- Even though the weight is extracted noncomputably, the identity character has weight one.
example :
    (MathlibExt.AlgebraicGeometry.EquivariantCharacterSources.actual_integer_character
      idCharacter).weight = 1 := by
  apply gmUnit_zpow_injective
  simpa [idCharacter] using
    (MathlibExt.AlgebraicGeometry.EquivariantCharacterSources.actual_integer_character
      idCharacter).normalized.symm
