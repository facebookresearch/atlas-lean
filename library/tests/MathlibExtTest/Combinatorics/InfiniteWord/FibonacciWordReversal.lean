/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.InfiniteWord.FibonacciWordReversal

open MetaMathlibExt

-- The first two words fix the alphabet; the third distinguishes the two concatenation orders.
example : ericksonFibWord 0 = [false] ∧ ericksonFibWord 1 = [true] ∧
    ericksonFibWord 2 = [false, true] := ⟨rfl, rfl, rfl⟩

-- One stage would not be a uniform bound: F₁ does not occur in F₂.
example : ¬ (ericksonFibWord 0).reverse <:+: ericksonFibWord 1 := by decide

-- The uniform bound supplies a strictly later witness at every index.
example (n : ℕ) : ∃ m > n, (ericksonFibWord n).reverse <:+: ericksonFibWord m :=
  ⟨n + 2, by omega, ericksonFibWord_reverse_isInfix_add_two n⟩

-- Reverse a proper nonpalindromic factor, not just an entire word.
example : ∃ m, [true, true, false] <:+: ericksonFibWord m :=
  (ericksonFibWord_factor_reverse_iff [false, true, true]).2 ⟨4, by decide⟩
