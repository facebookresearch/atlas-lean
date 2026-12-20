/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NonogramDefs

/-!
# Nonogram run lengths and the dimensions of empty pictures
-/

namespace CSLibExtTest.Complexity.NPComplete.NonogramDefs

open MetaMathlibExt.Complexity.NPComplete.Nonogram

example : Runs [true, false, false, true, true] = [1, 2] := rfl

example : Runs [false, false] = [] := rfl

example : NonogramFeasible ([], [[], []]) := by
  refine ⟨[], rfl, by simp, by simp, ?_⟩
  intro c hc
  match c, hc with
  | 0, _ => rfl
  | 1, _ => rfl

example : NonogramFeasible ([[], []], []) := by
  refine ⟨[[], []], rfl, by simp, ?_, by simp⟩
  intro r hr
  match r, hr with
  | 0, _ => rfl
  | 1, _ => rfl

end CSLibExtTest.Complexity.NPComplete.NonogramDefs
