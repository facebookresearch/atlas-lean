/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Data.Nat.CompositeCertificate
meta import MathlibExt.Data.Nat.CompositeCertificate

/-! # Factor fields and tight binary slack -/

#guard Nat.checkCompositeFactors 21 3 7
#guard !Nat.checkCompositeFactors 11 1 11
#guard !Nat.checkCompositeFactors 0 0 0
#guard !Nat.checkCompositeFactors 1 1 1

-- A product can use one bit fewer than the two fields taken together.
example : Nat.size 2 + Nat.size 2 = Nat.size 4 + 1 := by decide
-- It can also use the full sum of the widths.
example : Nat.size 3 + Nat.size 3 = Nat.size 9 := by decide

example : ∃ a b, a < 49 ∧ b < 49 ∧ Nat.checkCompositeFactors 49 a b = true ∧
    a.size + b.size ≤ Nat.size 49 + 1 :=
  (Nat.not_prime_iff_short_factor_certificate (by decide : 2 ≤ 49)).mp (by decide)

example : ¬ ∃ a b, a < 13 ∧ b < 13 ∧ Nat.checkCompositeFactors 13 a b = true ∧
    a.size + b.size ≤ Nat.size 13 + 2 := by
  rw [← Nat.not_prime_iff_two_bit_slack (by decide : 2 ≤ 13)]
  decide
