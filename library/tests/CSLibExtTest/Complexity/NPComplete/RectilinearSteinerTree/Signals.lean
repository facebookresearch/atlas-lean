/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Signals

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree Board

-- Taking both signals at the top is impossible even if the outputs are ignored below.
example (b : Board) (s : ℕ → ℕ → State) (h : b.Covered s) (hr : 0 < b.rows)
    (i : ℕ) (hi : 2 * i < b.width) (on : (s 0 (2 * i)).y) :
    ¬(s 0 (2 * i + 1)).y := by
  have drop := (h.runs 0 (2 * i) hr hi).2.2.2.2.2 on
  simpa [mate] using drop
