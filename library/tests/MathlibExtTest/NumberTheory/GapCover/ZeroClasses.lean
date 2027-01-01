/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.ZeroClasses
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.GapCover

-- A single smooth exception can use the one reserve prime.
example : IntervalCover 3 1 := by
  have h : gapPrimes 2 2 = ∅ := by simp [gapPrimes]
  let a : Draw (gapPrimes 2 2) := by rw [h]; intro p; exact (notMem_empty _ p.property).elim
  apply complete_cover (h := 2) le_rfl le_rfl le_rfl (by decide) (by decide) a a
  rw [show gapPrimes 2 1 = ∅ by decide,
    show ∑ n ∈ gapPrimes 2 2, avoids a {n} = 0 by exact sum_eq_zero fun n hn => by simp [h] at hn,
    show (gapPrimes 2 3).card = 1 by decide,
    show Nat.smoothNumbersUpTo 1 (2 + 1) = {1} by
      ext n
      rw [Nat.mem_smoothNumbersUpTo, mem_singleton]
      exact ⟨fun h => by have := Nat.ne_zero_of_mem_smoothNumbers h.2; omega,
        fun h => by simp [h, Nat.mem_smoothNumbers]⟩]
  norm_num
