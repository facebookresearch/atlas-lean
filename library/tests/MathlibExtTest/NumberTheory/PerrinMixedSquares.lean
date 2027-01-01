/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PerrinMixedSquares

namespace MetaMathlibExt

open PerrinNegSq

example {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (perrinSequence n : ℤ) ≠ perrinNeg m ^ 2 :=
  perrinSequence_ne_perrinNeg_sq hn hm

-- The first forward term vanishes and the backward term at index -1 is negative.
example : (perrinSequence 1 : ℤ) ≠ perrinNeg 1 ^ 2 :=
  perrinSequence_ne_perrinNeg_sq (by decide) (by decide)

example : (perrinSequence 6 : ℤ) ≠ perrinNeg 5 ^ 2 :=
  perrinSequence_ne_perrinNeg_sq (by decide) (by decide)

example : signedValue (-2) = 2 ∧ signedValue 0 = 3 ∧ signedValue 1 = -1 := by decide

example : Good 7 8 (-1) :=
  signed_sieve (i := 1) (j := 2) (Or.inr rfl) (by decide)

example : |((4 * 5 : ℕ) : ℤ) - 18| < 1640 :=
  (mixed_gap (h := 5) (k := 18) (r := 4) (Or.inr rfl) (by decide)).2

end MetaMathlibExt
