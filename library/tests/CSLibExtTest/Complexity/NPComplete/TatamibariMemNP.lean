/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TatamibariMemNP

/-!
# TATAMIBARI verifier tests

Exercise the decoded rectangle checks, compressed coverage and the four-corner rule.
Also check that the decision problem rejects an incomplete input frame.
-/

namespace CSLibExtTest.Complexity.NPComplete.TatamibariMemNP

open MetaMathlibExt.Complexity.NPComplete.Tatamibari

example : tatamibariDec ∈ Cslib.Complexity.NP := tatamibari_mem_NP

private def board (n : ℕ) : TatamibariInstance := (2, n, [(0, 0, 0), (1, 2, 2)])
private def partition : List Entry := [(0, 0, 0, 2, 2), (1, 0, 2, 2, 1)]

-- A square beside a vertical domino. Adding one column leaves a strip uncovered.
example : check (board 3) partition = true := by decide
example : check (board 4) partition = false := by decide

-- A horizontal clue in a square and an incomplete input frame are both rejected.
example : check (1, 1, [(0, 0, 1)]) [(0, 0, 0, 1, 1)] = false := by decide
example : tatamibariDec [true] = false := by rfl

-- Two occurrences of one clue cannot be certified by one rectangle, or by overlapping ones.
private def repeated : TatamibariInstance := (1, 1, [(0, 0, 0), (0, 0, 0)])
example : check repeated [(0, 0, 0, 1, 1)] = false := by decide
example : check repeated [(0, 0, 0, 1, 1), (1, 0, 0, 1, 1)] = false := by decide

-- Four singletons meet at (1,1); counting one of them twice is not a violation.
example : safe (0, 0, 0, 1, 1) (1, 0, 1, 1, 1) (2, 1, 0, 1, 1) (3, 1, 1, 1, 1) = false := by
  decide
example : safe (0, 0, 0, 1, 1) (1, 0, 1, 1, 1) (2, 1, 0, 1, 1) (2, 1, 0, 1, 1) = true := by
  decide

end CSLibExtTest.Complexity.NPComplete.TatamibariMemNP
