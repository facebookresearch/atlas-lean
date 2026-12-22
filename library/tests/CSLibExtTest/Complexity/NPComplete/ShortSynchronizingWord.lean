/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ShortSynchronizingWord

/-! Tests for SHORT SYNCHRONIZING WORD, including the empty alphabet and malformed tables. -/

namespace MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord

open BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec shortSynchronizingWordDec :=
  satDec_polyManyOneRed_shortSynchronizingWord

-- With one state the empty word suffices, even with no letters.
example : shortSynchronizingWordDec
    (bitEncode ((1, 0, [[]], 0) : ShortSynchronizingWordInstance)) = true := by
  simp only [shortSynchronizingWordDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], [], by decide, by decide⟩

-- Missing entries must be rejected even though the transition function supplies defaults.
example : shortSynchronizingWordDec
    (bitEncode ((1, 1, [[]], 0) : ShortSynchronizingWordInstance)) = false := by
  simp [shortSynchronizingWordDec, WellFormed]

-- The two letters discharge different requirements, with state zero absorbing.
example : ShortSynchronizingWordFeasible (3, 2, [[0, 0], [0, 1], [2, 0]], 2) := by
  exact ⟨[0, 1], by decide, by decide⟩

end MetaMathlibExt.Complexity.NPComplete.ShortSynchronizingWord
