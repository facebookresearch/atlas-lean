/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.BusyBeaverBlockOfOnes

open Cslib.BusyBeaver Cslib.BusyBeaverWanted

-- The smallest permitted block contains two ones and ends at the head.
example : ∃ (M : Machine 2) (h : Halts M),
    let c := run M (haltTime M h)
    c.tape (c.head - 1) = 1 ∧ c.tape c.head = 1 ∧ c.tape (c.head + 1) ≠ 1 := by
  obtain ⟨M, h, _, cells⟩ := exists_block_of_ones_wanted 1 le_rfl
  refine ⟨M, h, ?_⟩
  refine ⟨(cells _).2 ?_, (cells _).2 ?_, fun h' => ?_⟩
  · simp [Set.mem_Icc]
  · simp [Set.mem_Icc]
  · have := (cells _).1 h'
    simp [Set.mem_Icc] at this
