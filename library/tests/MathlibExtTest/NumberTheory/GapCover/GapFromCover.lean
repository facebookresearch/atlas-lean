/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.GapFromCover
import Mathlib.Tactic

open Real MathlibExt.NumberTheory.GapCover

example : ∃ n : ℕ, 0 < n ∧ Nat.primeCounting 3 ≤ n ∧ log n ≤ 4 * (3 : ℕ) ∧
    3 < primeGap (n - 1) := by
  apply IntervalCover.exists_gap _ (by decide)
  refine ⟨fun p => if p = 2 then 1 else 2, fun n hn => ?_⟩
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hn
  interval_cases n
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
