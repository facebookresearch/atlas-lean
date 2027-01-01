/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Module.EssentialMap
import Mathlib.Data.ZMod.Basic

/-!
# Essential injections over the integers

Doubling gives an essential injection. In a module with torsion, checking only that the
scalar is nonzero would accept the inclusion of the zero submodule of `ZMod 2`.
-/

namespace MathlibExtTest.Algebra.Module.EssentialMap

open MathlibExt.Algebra.Module.EssentialMap

/-- Multiplication by two on the integers is essential: each nonzero integer has a nonzero
multiple in the image. -/
example : ∃ hu : Function.Injective (LinearMap.mulLeft ℤ (2 : ℤ)),
    essential (LinearMap.mulLeft ℤ (2 : ℤ)) hu := by
  have hu : Function.Injective (LinearMap.mulLeft ℤ (2 : ℤ)) :=
    mul_right_injective₀ (by decide : (2 : ℤ) ≠ 0)
  refine ⟨hu, (rules _ hu).2.1.mpr ?_⟩
  intro y hy
  exact ⟨2, mul_ne_zero (by decide : (2 : ℤ) ≠ 0) hy, y, rfl⟩

/-- Two is a nonzero integer sending every element of `ZMod 2` to zero, but the zero
submodule is not essential. -/
example : (∀ y : ZMod 2, ∃ r : ℤ, r ≠ 0 ∧ r • y ∈ (⊥ : Submodule ℤ (ZMod 2))) ∧
    ¬extension (⊥ : Submodule ℤ (ZMod 2)) := by
  constructor
  · intro y
    refine ⟨2, by decide, ?_⟩
    rw [Submodule.mem_bot, zsmul_eq_mul]
    change (2 : ZMod 2) * y = 0
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  · intro h
    let S : Submodule ℤ (ZMod 2) := ⊥
    have hn := ((rules S.subtype S.subtype_injective).2.2 S).mp h ⊤ top_ne_bot
    exact hn (by simp [S])

end MathlibExtTest.Algebra.Module.EssentialMap
