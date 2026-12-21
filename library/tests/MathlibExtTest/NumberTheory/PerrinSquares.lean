/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PerrinSquares

namespace MetaMathlibExt

example : perrinSequence 1 = perrinSequence 1 ^ 2 :=
  (perrinSequence_eq_sq_iff (by decide) (by decide)).2 ⟨rfl, rfl⟩

-- The indices are positive; the value in the unique solution is not.
example {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : perrinSequence n = perrinSequence m ^ 2) :
    perrinSequence n = 0 := by
  rw [((perrinSequence_eq_sq_iff hn hm).1 h).1]; rfl

-- The decrease and the repeated term preclude assuming strict monotonicity from index one.
example : perrinSequence 4 < perrinSequence 3 ∧ perrinSequence 5 = perrinSequence 6 := by decide

example : perrinSequence 17 < perrinSequence 9 ^ 2 ∧ perrinSequence 9 ^ 2 < perrinSequence 18 := by
  decide

-- Doubling the index gives a nonzero correction from the backwards sequence.
example {m : ℕ} (hm : 0 < m) : perrinSequence (2 * m) ≠ perrinSequence m ^ 2 := by
  intro h
  have hi := ((perrinSequence_eq_sq_iff (n := 2 * m) (by omega) hm).1 h).1
  omega

example : (perrinSequence 10 : ℤ) + 2 * perrinNeg 5 = (perrinSequence 5 : ℤ) ^ 2 ∧
    (perrinSequence 12 : ℤ) + 2 * perrinNeg 6 = (perrinSequence 6 : ℤ) ^ 2 := by decide

end MetaMathlibExt
