/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBufferMemNP

/-!
# Tests for certificates of two-processor flow-shop schedules with bounded buffer
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBuffer

open MetaMathlibExt.BitstringEncoding

-- Waiting intervals [1, 3) and [2, 4) overlap. Each job needs its own slot.
private def overlapping (slot : ℕ) : Cert :=
  (2, [(0, (0, 1), (3, 4), 0), (1, (1, 2), (4, 5), slot)])

example : check ([(1, 1), (1, 1)], 5, 2) (overlapping 1) = true := by decide
example : check ([(1, 1), (1, 1)], 5, 2) (overlapping 0) = false := by decide
example : check ([(1, 1), (1, 1)], 5, 1) (overlapping 1) = false := by decide

-- A slot can be reused at the instant its occupant starts on processor 2.
example : check ([(1, 1), (1, 1)], 4, 1)
    (2, [(0, (0, 1), (2, 3), 0), (1, (1, 2), (3, 4), 0)]) = true := by decide

-- Empty intervals need no slots, but even zero-duration tasks must have distinct starts.
example : check ([(0, 0)], 1, 0) (1, [(0, (0, 0), (0, 0), 0)]) = true := by decide
example : check ([(0, 0), (0, 0)], 1, 0)
    (2, [(0, (0, 0), (0, 0), 0), (1, (0, 0), (0, 0), 0)]) = false := by decide

-- Repeating the last job does not cover the missing first job.
example : check ([(0, 0), (0, 0)], 1, 0)
    (2, [(1, (0, 0), (0, 0), 0), (1, (0, 0), (0, 0), 0)]) = false := by decide

-- The actual bit-string verifier accepts the empty schedule but not a truncated certificate.
example : verify (bitEncode (([], 1, 0) : Inst), bitEncode ((0, []) : Cert)) = true := by decide
example : verify (bitEncode (([], 1, 0) : Inst), [true]) = false := by decide

example : twoProcessorFlowShopBoundedBufferDec ∈ Cslib.Complexity.NP :=
  twoProcessorFlowShopBoundedBuffer_mem_NP

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBuffer
