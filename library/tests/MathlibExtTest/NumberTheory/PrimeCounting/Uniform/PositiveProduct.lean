/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.Uniform.PositiveProduct

open DirichletCharacter
open scoped ComplexOrder

#print axioms DirichletCharacter.fourProduct_alternating
#print axioms DirichletCharacter.mul_apply_natCast

example (χ : DirichletCharacter ℂ 3) (ψ : DirichletCharacter ℂ 4) :
    χ.mul ψ (2 : ℕ) = 0 := by
  rw [mul_apply_natCast, ψ.map_nonunit (by rw [ZMod.isUnit_iff_coprime]; decide : ¬IsUnit ((2 : ℕ) : ZMod 4)), mul_zero]

example (χ : DirichletCharacter ℂ 3) (ψ : DirichletCharacter ℂ 4)
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) :
    letI : NeZero (Nat.lcm 3 4) := ⟨by decide⟩
    0 ≤ -deriv (fourProduct χ ψ) 2 / fourProduct χ ψ 2 := by
  let : NeZero (Nat.lcm 3 4) := ⟨by decide⟩
  simpa using fourProduct_alternating hχ hψ (x := 2) (by norm_num) 1
