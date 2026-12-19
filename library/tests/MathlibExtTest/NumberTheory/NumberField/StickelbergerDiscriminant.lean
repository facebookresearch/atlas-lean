/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.StickelbergerDiscriminant

/-!
# Tests for Stickelberger's theorem on the discriminant of a number field
-/

set_option autoImplicit false

@[expose] public section

namespace StickelbergerDiscriminantTest

open NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- No number field has a discriminant congruent to `2` or `3` modulo `4`. -/
example : ¬ discr K ≡ 2 [ZMOD 4] ∧ ¬ discr K ≡ 3 [ZMOD 4] := by
  unfold Int.ModEq
  have := discr_emod_four_eq_zero_or_one K
  omega

/-- The discriminant is `4k` or `4k + 1` for some integer `k`. -/
example : ∃ k : ℤ, discr K = 4 * k ∨ discr K = 4 * k + 1 :=
  ⟨discr K / 4, by have := discr_emod_four_eq_zero_or_one K; omega⟩

/-- The theorem is consistent with `discr ℚ = 1`. -/
example : discr ℚ % 4 = 1 := by
  rw [discr_rat]
  rfl

end StickelbergerDiscriminantTest
