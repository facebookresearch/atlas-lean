/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.SupportBound

/-! # The reservation at 953 and two boundary cases -/

namespace MetaMathlibExt.OddPerfectSupport

example : reserve [5, 7, 31, 11, 13, 17, 19, 953] 2 10 = 2365481761 := by decide
example : reserve [5, 7, 31, 11, 13, 17, 19, 953] 2 9 = 0 := by decide
example : reserve [5, 7, 31, 11, 13, 17, 19, 101] 2 10 = 0 := by decide

example {N E : ℕ} (h : Candidate N E) (h₁ : (residue N 5).card ≤ 5)
    (h₂ : (residue N 25).card ≤ 2) (h₃ : 40 ≤ N.factorization 5) :
    22 ≤ (E + 1).factorization 5 := by
  have hu := h.five_bound
  have hv := Nat.mul_le_mul (Nat.add_le_add_right h₁ 1) (Nat.add_le_add_right h₂ 1)
  omega

end MetaMathlibExt.OddPerfectSupport
