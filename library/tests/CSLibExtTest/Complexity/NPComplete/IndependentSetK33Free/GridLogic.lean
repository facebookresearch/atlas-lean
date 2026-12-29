/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.GridLogic

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open MetaMathlibExt.Complexity.NPComplete.TriangleFreeIndependentSet

example : locate 3 (addr 3 2 1 310) = (2, 1, 310) := by decide

example : ¬ TriangleFreeIndependentSetFeasible (grid 1 1 [false, false]) := by
  rw [feasible_iff_wired (by decide)]
  rintro ⟨_, w, h⟩
  obtain ⟨hl, hr, hstep⟩ := h 0 (by decide)
  have hs := hstep 0 (by decide)
  rw [hl, hr] at hs
  exact Bool.false_ne_true hs.symm
