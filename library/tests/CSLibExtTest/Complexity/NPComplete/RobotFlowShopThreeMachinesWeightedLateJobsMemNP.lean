/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobsMemNP

/-! # Tests for the robot flow shop verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobs

open BitstringEncoding

example : robotFlowShopThreeMachinesWeightedLateJobsDec ∈ Cslib.Complexity.NP :=
  robotFlowShopThreeMachinesWeightedLateJobs_mem_NP

-- An empty transport inside another transport occupies no slot. Touching endpoints are legal.
example : separate 2 5 3 0 = true := by decide
example : separate 2 5 7 1 = true := by decide
example : separate 2 5 6 1 = false := by decide

-- Distinct copies of the same job cannot reuse a machine start, even with empty transports.
example : compatible 0 1 (0, 0, 3, 1) (0, 0, 3, 1)
    ⟨0, 1, 1, 2, 2, 0⟩ ⟨0, 1, 1, 2, 2, 0⟩ = false := by decide

-- A first transport conflicts with a second transport despite distinct machine starts.
example : compatible 1 0 (1, 1, 8, 1) (1, 1, 8, 1)
    ⟨2, 3, 4, 5, 6, 0⟩ ⟨0, 1, 2, 3, 4, 0⟩ = false := by decide

private def sample (d k : ℕ) := bitEncode ([(1, 1, d, 3)], k)

private def receipt (p : ℕ) := witness 1 fun j =>
  if j = 0 then ⟨0, 1, 2, 3, 4, 0⟩ else ⟨0, 0, 0, 0, 0, p⟩

-- Deadline equality, exact budget, omitted charge, and excess charge.
example : verify (sample 5 0, receipt 0) = true := by decide +kernel
example : verify (sample 4 3, receipt 3) = true := by decide +kernel
example : verify (sample 4 3, receipt 0) = false := by decide +kernel
example : verify (sample 4 2, receipt 3) = false := by decide +kernel

-- Skipping the final index would hide the excess charge.
example : verify (sample 4 2, delimit (bitEncode [0]) ++
    Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame (receipt 3)) = false := by
  decide +kernel

-- A noncanonical bound payload still contributes its decoded value.
example : Computability.decodeNat [false] = 2 := by decide
example : verify (delimit (bitEncode ([(1, 1, 4, 2)] : List Data)) ++ [false], receipt 2) =
    true := by decide +kernel
example : verify (delimit (bitEncode ([(1, 1, 4, 3)] : List Data)) ++ [false], receipt 3) =
    false := by decide +kernel

example : verify ([true], receipt 0) = false := by decide
example : verify (bitEncode (([] : List Data), 0), witness 0 fun _ => ⟨0, 0, 0, 0, 0, 0⟩) =
    true := by decide

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesWeightedLateJobs
