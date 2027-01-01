/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CountableFamilyGeneratingVarietiesKourovka4Problem47.Affine

namespace GroupLawSeparation

attribute [local instance] commutatorElement

example (a : A) (i : Q) : ⁅i ^ 0, translate a⁆ = translate 0 := by
  rw [comm_translate, Nat.cast_zero, zero_mul, H, shift_zero, add_twice]

example (a : A) : ⁅(⟨0, 1, 1⟩ : Q), translate a⁆ ^ 3 = translate (H 1 a) := by
  have he := comm_translate (⟨0, 1, 1⟩ : Q) 1 a
  rw [pow_one, Nat.cast_one, one_mul] at he
  rw [comm_cube, he]
  rfl

example (i j : Q) : ⁅⁅i, j⁆ ^ 2, ⁅j, i⁆ ^ 3⁆ = 1 := comm_powers i j j i

end GroupLawSeparation
