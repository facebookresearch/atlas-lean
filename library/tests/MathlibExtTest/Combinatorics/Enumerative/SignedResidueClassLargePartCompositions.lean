/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SignedResidueClassLargePartCompositions
import MathlibExt.Combinatorics.Enumerative.SignedResiduePartCompositions

namespace MetaMathlibExt

-- With `r = 2` and `s = 1`, the allowed parts are the even integers at least four.
-- At `n = 4`, only `[6]` contributes (the second nonzero residue).
example : compositionOddMinusEven (4 + 3 - 1)
    (fun c => ∀ a ∈ c.blocks, 3 ≤ a ∧ a % 2 = (3 + 1) % 2) = 1 := by
  rw [compositionOddMinusEven_parts_ge_modEq 3 4 2 1 (by decide) (by decide) (by decide)]
  decide

-- At `n = 8`, `[10]` contributes +1 and `[4, 6]`, `[6, 4]` each contribute −1.
example : compositionOddMinusEven (8 + 3 - 1)
    (fun c => ∀ a ∈ c.blocks, 3 ≤ a ∧ a % 2 = (3 + 1) % 2) = -1 := by
  rw [compositionOddMinusEven_parts_ge_modEq 3 8 2 1 (by decide) (by decide) (by decide)]
  decide

-- At `n = 6`, `[8]` and `[4, 4]` cancel.
example : compositionOddMinusEven (6 + 3 - 1)
    (fun c => ∀ a ∈ c.blocks, 3 ≤ a ∧ a % 2 = (3 + 1) % 2) = 0 := by
  rw [compositionOddMinusEven_parts_ge_modEq 3 6 2 1 (by decide) (by decide) (by decide)]
  decide

-- At `n = 3`, the total is odd, so there are no eligible compositions.
example : compositionOddMinusEven (3 + 3 - 1)
    (fun c => ∀ a ∈ c.blocks, 3 ≤ a ∧ a % 2 = (3 + 1) % 2) = 0 := by
  rw [compositionOddMinusEven_parts_ge_modEq 3 3 2 1 (by decide) (by decide) (by decide)]
  decide

-- Client of the positive and vanishing clauses, with named parameters.
example :
    compositionOddMinusEven (10 + (2 * 2 - 1) - 1)
        (fun c => ∀ a ∈ c.blocks, 2 * 2 - 1 ≤ a ∧ a % 2 = (2 * 2 - 1 + 1) % 2) = -1 ∧
      compositionOddMinusEven (6 + (2 * 2 - 1) - 1)
        (fun c => ∀ a ∈ c.blocks, 2 * 2 - 1 ≤ a ∧ a % 2 = (2 * 2 - 1 + 1) % 2) = 0 := by
  exact ⟨(compositionOddMinusEven_parts_ge_modEq_two_mul_sub
    (n := 10) (r := 2) (s := 1) (by decide) (by decide)).1 1 (by decide),
    (compositionOddMinusEven_parts_ge_modEq_two_mul_sub
      (n := 6) (r := 2) (s := 1) (by decide) (by decide)).2 (by intro j; omega)⟩

end MetaMathlibExt
