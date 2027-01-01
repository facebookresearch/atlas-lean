/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RobotFlowShopConstantTransportMemNP

/-!
# Tests for the F2;R1|t_j=T|C_max verifier

The verifier runs on real encodings. In the main instance two jobs each need one unit on `M₁`, one
unit of transport and one unit on `M₂`: job `0` uses `M₁`, the robot and `M₂` in `[0, 1)`, `[1, 2)`
and `[2, 3)`, and job `1` each one unit later, so the makespan is `4`. A certificate lists the flow
shop `M₁`, robot, `M₂` of the instance and the start times of the jobs on the three.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport

open MetaMathlibExt.BitstringEncoding

example : robotFlowShopConstantTransportDec ∈ Cslib.Complexity.NP :=
  robotFlowShopConstantTransport_mem_NP

-- Two unit jobs with transport time `1` and bound `K`.
private abbrev units (K : ℕ) : RobotFlowShopConstantTransportInstance := ([(1, 1), (1, 1)], 1, K)

-- The schedule meets the bound `4` exactly.
example : fitsRaw (bitEncode (units 4))
    (bitEncode ((toFlowShop (units 4), [[0, 1, 2], [1, 2, 3]]) : Cert)) = true := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- One below, the bound `3` is missed by job `1`.
example : fitsRaw (bitEncode (units 3))
    (bitEncode ((toFlowShop (units 3), [[0, 1, 2], [1, 2, 3]]) : Cert)) = false := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Job `1` has no work on `M₁`, and both jobs ride the robot in `[1, 2)`: every precedence and the
-- bound `4` hold and neither machine runs two jobs at once, but the robot carries two jobs at once.
example : fitsRaw (bitEncode (([(1, 1), (0, 1)], 1, 4) : RobotFlowShopConstantTransportInstance))
    (bitEncode ((toFlowShop ([(1, 1), (0, 1)], 1, 4), [[0, 1, 2], [0, 1, 3]]) : Cert)) =
      false := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- With transport time `0` instead of `1` the schedule would fit the bound `3`, but that flow shop
-- is not the one of the instance.
example : fitsRaw (bitEncode (units 3))
    (bitEncode (((3, [[1, 0, 1], [1, 0, 1]], 3), [[0, 1, 1], [1, 2, 2]]) : Cert)) = false := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- With the bound `0` the certificate plays no role: a job without work fits when the transport
-- time is `0` and not when it is `1`, and without jobs any transport time fits.
example : fitsRaw (bitEncode (([(0, 0)], 0, 0) : RobotFlowShopConstantTransportInstance))
    (bitEncode (((0, [], 0), []) : Cert)) = true := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : fitsRaw (bitEncode (([(0, 0)], 1, 0) : RobotFlowShopConstantTransportInstance))
    (bitEncode (((0, [], 0), []) : Cert)) = false := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : fitsRaw (bitEncode (([], 5, 0) : RobotFlowShopConstantTransportInstance))
    (bitEncode (((0, [], 0), []) : Cert)) = true := by
  rw [fitsRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- A certificate string that does not decode is rejected.
example : fitsRaw (bitEncode (units 4)) [true] = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport
