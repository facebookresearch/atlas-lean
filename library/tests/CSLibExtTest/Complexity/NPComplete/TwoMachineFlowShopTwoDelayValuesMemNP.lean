/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValuesMemNP

/-!
# Tests for the TWO-MACHINE FLOW SHOP WITH TWO DELAY VALUES verifier

The verifier runs on real encodings of an instance with delay values `1` and `0` and two jobs, each
with one unit of work on each machine: job `0` has delay `1`, job `1` delay `0`. Job `0` runs on
`M₁` in `[0, 1)` and on `M₂` in `[2, 3)`, job `1` on `M₁` in `[1, 2)` and on `M₂` in `[3, 4)`, so
the makespan is `4`. The certificate lists FLOW-SHOP SCHEDULING's instance with two processors, the
task lengths and the bound, and then the start times of the jobs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues

open MetaMathlibExt.BitstringEncoding

example : twoMachineFlowShopTwoDelayValuesDec ∈ Cslib.Complexity.NP :=
  twoMachineFlowShopTwoDelayValues_mem_NP

-- The instance with bound `K`.
private abbrev two (K : ℕ) : TwoMachineFlowShopTwoDelayValuesInstance :=
  (1, 0, [(1, 1, 1), (1, 1, 0)], K)

-- A certificate with bound `D` and start rows `S`.
private abbrev cert (D : ℕ) (S : List (List ℕ)) : Cert :=
  ((2, [[1, 1], [1, 1]], D), S)

-- The schedule meets the bound `4` exactly.
example : fitsRaw (bitEncode (two 4)) (bitEncode (cert 4 [[0, 2], [1, 3]])) = true := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- One below, the bound `3` is missed by job `1`.
example : fitsRaw (bitEncode (two 3)) (bitEncode (cert 3 [[0, 2], [1, 3]])) = false := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Both jobs on `M₂` at time `2`: every delay and completion time is met, but `M₂` runs two tasks
-- at once.
example : fitsRaw (bitEncode (two 4)) (bitEncode (cert 4 [[0, 2], [1, 2]])) = false := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Job `0` on `M₂` at time `1`: FLOW-SHOP SCHEDULING's conditions hold, but the delay `1` of job
-- `0` is not kept.
example : fitsRaw (bitEncode (two 4)) (bitEncode (cert 4 [[0, 1], [1, 3]])) = false := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Listed task lengths that are not those of the jobs: with a length `0` for job `0` on `M₂`, the
-- schedule would fit the bound `3`.
example : fitsRaw (bitEncode (two 3))
    (bitEncode (((2, [[1, 0], [1, 1]], 3), [[0, 2], [1, 2]]) : Cert)) = false := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A delay outside the two values is rejected.
example : fitsRaw (bitEncode ((1, 0, [(1, 1, 2), (1, 1, 0)], 5) :
    TwoMachineFlowShopTwoDelayValuesInstance)) (bitEncode (cert 5 [[0, 3], [1, 4]])) = false := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- With the bound `0`, a job without work fits with any certificate.
example : fitsRaw (bitEncode ((0, 0, [(0, 0, 0)], 0) : TwoMachineFlowShopTwoDelayValuesInstance))
    (bitEncode (((0, [], 0), []) : Cert)) = true := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A certificate string that does not decode is rejected.
example : fitsRaw (bitEncode (two 4)) [true] = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues
