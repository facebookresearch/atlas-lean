/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Trace

/-!
# Replay of bounded prefix reversals

Check the empty instance, a two-flip sort, a tight budget, invalid flips,
and rejection of a list with a repeated value.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example : verify (([], 0), []) := by decide

example : verify (([2, 3, 1], 2), [2, 3]) := by decide

example : verify (([2, 3, 1], 1), [2, 3]) = false := by decide

example : verify (([1, 2], 1), [0]) = false := by decide

example : verify (([2, 1], 1), [3]) = false := by decide

example : verify (([1, 1], 9), []) = false := by decide

example : ∃ rs : List ℕ, rs.length ≤ 4 ∧ verify (([2, 1], 1000), rs) := by
  obtain ⟨hp, hf⟩ := verify_sound (i := ([2, 1], 1000)) (rs := [2]) (by decide)
  exact verify_short hp hf
