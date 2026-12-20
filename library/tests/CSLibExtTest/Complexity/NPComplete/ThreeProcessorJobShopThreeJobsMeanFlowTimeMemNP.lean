/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTimeMemNP

/-! # Three-processor job-shop mean flow time certificate tests -/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime

open BitstringEncoding JobShopScheduling

example : threeProcessorJobShopThreeJobsMeanFlowTimeDec ∈ Cslib.Complexity.NP :=
  threeProcessorJobShopThreeJobsMeanFlowTime_mem_NP

-- Three jobs of one task of length `1` on processors `1`, `2` and `3` run together, each
-- completing at time `1`.
private def spread (K : ℕ) : List Bool :=
  bitEncode ((3, [[(1, 1)], [(1, 2)], [(1, 3)]], K) : JobShopSchedulingInstance)

private def spreadCert : Cert := ((1, [(0, 1, 1)]), (1, [(0, 1, 2)]), (1, [(0, 1, 3)]))

example : verify (spread 3, bitEncode spreadCert) = true := by decide +kernel

-- The completion times sum to more than the bound `2`.
example : verify (spread 2, bitEncode spreadCert) = false := by decide +kernel

-- Bit strings that encode no instance, or no certificate, are rejected.
example : verify ([true], bitEncode spreadCert) = false := by decide +kernel
example : verify (spread 3, [true]) = false := by decide +kernel
example : verify (spread 3, (bitEncode spreadCert).dropLast) = false := by decide +kernel

-- The instance needs three processors and three jobs.
example : verify (bitEncode ((2, [[(1, 1)], [(1, 2)], [(1, 3)]], 3) : JobShopSchedulingInstance),
    bitEncode spreadCert) = false := by decide +kernel
example : verify (bitEncode ((3, [[(1, 1)], [(1, 2)]], 3) : JobShopSchedulingInstance),
    bitEncode spreadCert) = false := by decide +kernel

-- Two jobs on processor `1` must not overlap: the second one waits for the first.
private def shared : List Bool :=
  bitEncode ((3, [[(1, 1)], [(1, 1)], [(1, 2)]], 4) : JobShopSchedulingInstance)

example : verify (shared, bitEncode
    (((1, [(0, 1, 1)]), (2, [(1, 1, 1)]), (1, [(0, 1, 2)])) : Cert)) = true := by decide +kernel
example : verify (shared, bitEncode
    (((1, [(0, 1, 1)]), (1, [(0, 1, 1)]), (1, [(0, 1, 2)])) : Cert)) = false := by
  decide +kernel

-- Within a job, tasks of length `0` on processors `1`, `2`, `1` may not all start at time `0`:
-- its first and third tasks would share processor `1` and a start time.
private def zeros : List Bool :=
  bitEncode ((3, [[(0, 1), (0, 2), (0, 1)], [(1, 3)], [(1, 3)]], 4) : JobShopSchedulingInstance)

example : verify (zeros, bitEncode
    (((1, [(0, 0, 1), (0, 0, 2), (1, 0, 1)]), (1, [(0, 1, 3)]), (2, [(1, 1, 3)])) : Cert)) =
      true := by
  decide +kernel
example : verify (zeros, bitEncode
    (((0, [(0, 0, 1), (0, 0, 2), (0, 0, 1)]), (1, [(0, 1, 3)]), (2, [(1, 1, 3)])) : Cert)) =
      false := by
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorJobShopThreeJobsMeanFlowTime
