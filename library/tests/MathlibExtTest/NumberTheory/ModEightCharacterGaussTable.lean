/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModEightCharacterGaussTable

open MetaMathlibExt Complex

example : ∃ χ : DirichletCharacter ℂ 8, ¬χ.IsPrimitive ∧ gaussSum χ ZMod.stdAddChar = 0 ∧
    gaussSum χ (ZMod.stdAddChar.mulShift (2 : ZMod 8)) = 4 * I := by
  obtain ⟨c,_,_,_,_,_,h,g,t⟩ := mod_eight_character_gauss_table
  exact ⟨c 1,fun H ↦ (by decide : ¬2 ≤ (1 : Fin 4).val) ((h 1).mp H),g 1,t⟩

-- The exceptional row vanishes at `2`, yet its Gauss sum at frequency two is `4i`.
example : ∃ χ : DirichletCharacter ℂ 8, ¬χ.IsPrimitive ∧ χ 2 = 0 ∧
    gaussSum χ (ZMod.stdAddChar.mulShift (2 : ZMod 8)) = 4 * I := by
  obtain ⟨c,_,_,_,_,_,h,_,t⟩ := mod_eight_character_gauss_table
  refine ⟨c 1,fun H ↦ (by decide : ¬2 ≤ (1 : Fin 4).val) ((h 1).mp H),?_,t⟩
  exact MulChar.map_nonunit _ (by decide : ¬IsUnit (2 : ZMod 8))

-- The odd primitive character `χ₈'` (with `χ₈' (-1) = -1`) has Gauss sum `+i√8`.
example : ∃ χ : DirichletCharacter ℂ 8, (∀ a, χ a = (ZMod.χ₈' a : ℂ)) ∧ χ.IsPrimitive ∧
    gaussSum χ ZMod.stdAddChar = Real.sqrt 8 * I := by
  obtain ⟨c,_,_,_,_,h3,h,g,_⟩ := mod_eight_character_gauss_table
  exact ⟨c 3,h3,(h 3).mpr (by decide),g 3⟩

example : ZMod.χ₈' (-1) = -1 := by decide
