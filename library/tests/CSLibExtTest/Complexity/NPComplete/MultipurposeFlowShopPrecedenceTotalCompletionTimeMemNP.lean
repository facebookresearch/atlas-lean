/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTimeMemNP

/-!
# MPM flow shop with precedence constraints and total completion time belongs to NP: tests

The verifier that NP membership provides, run on encoded instances and certificates: one stage
with one machine and two unit jobs, job `0` preceding job `1`. Starting job `j` at time `j`
completes the jobs at times `1` and `2`, so the running sums are `0, 1, 3`: the verifier accepts
this certificate for the bound `K = 3` and rejects it for `K = 2`. It rejects starting job `1`
first, which breaks the precedence pair although the running sums are recomputed from the new
completion times, and it rejects the encoding of the good certificate cut short by one bit.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTimeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTime

-- The theorem, in the form stated for the problem.
example : multipurposeFlowShopPrecedenceTotalCompletionTimeDec ∈ Cslib.Complexity.NP :=
  multipurposeFlowShopPrecedenceTotalCompletionTime_mem_NP

-- Job `j` starts at time `j` on machine `0`: completion times `1, 2`, running sums `0, 1, 3`.
private abbrev good : Cert :=
  (1, 2, [0, 1], [0], [[0], [1]], [[0], [0]], [1, 2], [0, 1, 3])

-- Job `1` starts first: completion times `2, 1`, running sums `0, 2, 3`.
private abbrev swapped : Cert :=
  (1, 2, [0, 1], [0], [[1], [0]], [[0], [0]], [2, 1], [0, 2, 3])

-- The instances: one stage with machine `0`, two unit jobs, job `0` before job `1`, and the bound
-- `K = 3` or `K = 2`.

-- Accepted at the exact budget `K = 3`.
example : verifier (bitEncode ((1, [[0]], [[1], [1]], [(0, 1)], 3) :
    MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance), bitEncode good) = true := by
  decide +kernel

-- Rejected just below it.
example : verifier (bitEncode ((1, [[0]], [[1], [1]], [(0, 1)], 2) :
    MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance), bitEncode good) = false := by
  decide +kernel

-- Starting job `1` first breaks the pair `(0, 1)`.
example : verifier (bitEncode ((1, [[0]], [[1], [1]], [(0, 1)], 3) :
    MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance), bitEncode swapped) = false := by
  decide +kernel

-- A certificate that does not decode.
example : verifier (bitEncode ((1, [[0]], [[1], [1]], [(0, 1)], 3) :
    MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance), (bitEncode good).dropLast) =
      false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTimeMemNP
