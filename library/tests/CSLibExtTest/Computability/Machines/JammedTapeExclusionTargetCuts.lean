/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.JammedTapeExclusionTargetCuts
public meta import CSLibExt.Computability.Machines.JammedTapeExclusionTargetCuts

import Mathlib.Tactic
open TapeJam
private def h (i : ℕ) : ℤ := if i=0 then 0 else 1
example : ¬blocked h [(0,3)] 1 0 3 := by norm_num [blocked,h]
example : blocked h [(0,3)] 1 0 4 := by norm_num [blocked,h]

/-! The guarded policy on the same tape, with target the mark moved from cell 0 to cell 1. -/
private def t (i : ℕ) : ℤ := if i ≤ 1 then 0 else 1
-- With the opportunity at site 0 available (price 3, budget 3: the jam is unaffordable), the
-- policy moves the mark and reaches the target at every cut.
#guard (List.range 5).all fun i => guarded h t [(0, false)] i == t i
-- With that opportunity jammed (affordable under budget 4), the cut at 1 stays above the target.
#guard guarded h t [(0, true)] 1 == 1 && t 1 == 0
-- Without any opportunity the policy keeps the starting tape.
#guard (List.range 5).all fun i => guarded h t [] i == h i
