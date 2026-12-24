/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ZaslavskyAntiFibonacci

open MetaMathlibExt

-- The first two substitutions give both possible letters, including the last
-- valid index of the word of length four.
example : periodDoubling 0 = 1 ∧ periodDoubling 1 = 0 ∧ periodDoubling 3 = 1 := by
  rw [← periodDoublingWord_getD (show 3 < 2 ^ 2 by decide)]
  decide

-- The two choices of the skipped position already occur in the first two blocks.
example : antiFibonacciA 2 = 4 ∧ antiFibonacciC 2 = 9 ∧
    antiFibonacciA 4 = 8 ∧ antiFibonacciC 4 = 18 := by
  have h₀ := zaslavsky_antiFibonacci 0
  have h₁ := zaslavsky_antiFibonacci 1
  exact ⟨h₀.2.2.2.2.1, h₀.2.1, h₁.2.2.2.2.1, h₁.2.1⟩

-- The period-doubling corrections to the even sum and its first summand cancel.
example (k : ℕ) : antiFibonacciC (2 * k + 2) - antiFibonacciA (2 * k + 2) = 5 * (k + 1) := by
  obtain ⟨_, hc, _, _, ha, _⟩ := zaslavsky_antiFibonacci k
  omega
