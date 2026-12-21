/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeMemNP

/-! # Certificate checks for two-processor tree precedence scheduling -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime

example : twoProcessorTreePrecedenceCompletionTimeDec ∈ Cslib.Complexity.NP :=
  twoProcessorTreePrecedenceCompletionTime_mem_NP

-- Two consecutive jobs finish at 2 and 3. The common weight 3 makes the cost exactly 15.
private abbrev chain : Inst := (2, [(2, 3), (1, 3)], 15, [(0, 1)])
private abbrev witness : Cert :=
  (2, [0, 1, 2], [0, 2], [2, 3], [0, 2, 5], [(5, 15), (2, 6), (1, 3), (0, 0)])

example : twoProcessorTreePrecedenceCompletionTimeDec (BitstringEncoding.bitEncode chain) = true := by
  have h : Accept (chain, witness) := by
    simp +decide [Accept, Ledger, Shape, Timing, Cover, Edge, Each, Steps, Active, idx, start,
      finish]
  simp [twoProcessorTreePrecedenceCompletionTimeDec, BitstringEncoding.bitDecode_bitEncode, sound h]

-- A forged last product and a missing intermediate index must both fail.
example : ¬ Steps 3 [(5, 14), (2, 6), (1, 3), (0, 0)] := by simp +decide [Steps]

example : ¬ Ledger chain (2, [0, 2], [0, 2], [2, 3], [0, 2, 5], traceOf witness) := by
  intro h
  have := h.contains 1 (by decide)
  simp [idx] at this

-- The third start at time 2 creates a triple overlap, with no precedence edges involved.
example : ¬ Timing (2, [(4, 1), (2, 1), (1, 1)], 10, [])
    (3, [0, 1, 2, 3], [0, 1, 2], [4, 3, 3], [0, 4, 7, 10], []) := by
  intro h
  have := h.2 2 (by decide) (by decide) 0 (by decide) (by decide) 1 (by decide) (by decide)
    2 (by decide) (by decide) (by unfold Active; decide) (by unfold Active; decide)
    (by unfold Active; decide)
  simp at this

-- The empty schedule still needs the zero prefix and the zero product.
example : Accept ((2, [], 1, []), (0, [0], [], [], [0], [(0, 0)])) := by
  simp +decide [Accept, Ledger, Shape, Timing, Each, Steps, idx]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime
