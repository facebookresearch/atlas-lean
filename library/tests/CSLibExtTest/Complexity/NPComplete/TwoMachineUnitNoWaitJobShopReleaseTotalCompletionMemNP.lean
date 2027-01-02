/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletionMemNP

/-!
# Tests for the NP verifier of `J2|p_ij = 1; r_i; no-wait|ΣC_i`

The instances have two jobs released at time `0`: `A`, with one operation on machine `1` and then
one on machine `2`, and `B`, with one operation on machine `1`; and a bound `K`. The verifier of NP
membership runs on the encoded instance and an encoded certificate. The certificate `good` starts
`A` at time `0` and `B` at time `1`; both complete at time `2`, for a total of `4`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletion

open MetaMathlibExt BitstringEncoding

private abbrev jobA : List (ℕ × ℕ) × ℕ := ([(1, 1), (1, 2)], 0)

private abbrev jobB : List (ℕ × ℕ) × ℕ := ([(1, 1)], 0)

private abbrev inst (K : ℕ) : TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance :=
  ([jobA, jobB], K)

private abbrev good : Witness := ([(0, 2, [(1, 0), (2, 1)]), (2, 2, [(1, 1)])], 4)

-- With bound `4` the total meets the bound exactly, and the certificate is accepted.
private theorem accepted : verifier (bitEncode (inst 4), bitEncode good) = true := by
  decide +kernel

-- The accepted certificate gives a well-formed instance with a schedule meeting the bound.
example : WellFormed (inst 4) ∧
    TwoMachineUnitNoWaitJobShopReleaseTotalCompletionFeasible (inst 4) := by
  have hd : bitDecode (α := TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance × Witness)
      (delimit (bitEncode (inst 4)) ++ bitEncode good) = some (inst 4, good) :=
    bitDecode_bitEncode (inst 4, good)
  have hc : checks (delimit (bitEncode (inst 4)) ++ bitEncode good) = true := by
    simpa [verifier, hd] using accepted
  exact sound ((checks_iff hd).mp hc)

-- With bound `3` the same certificate is rejected.
example : verifier (bitEncode (inst 3), bitEncode good) = false := by
  decide +kernel

-- Starting `B` at time `0` puts both jobs on machine `1` at time `0`. The sums are recomputed for
-- the new completion time and the total `3` is within the bound, so only the conflict check
-- `apart` rejects the certificate.
private abbrev clash : Witness := ([(0, 2, [(1, 0), (2, 1)]), (2, 1, [(1, 0)])], 3)

example : (((inst 4).1.zip clash.1).all fun p => jobRow p.1 p.2) = true ∧
    totalsOk clash.1 clash.2 = true ∧ apart clash.1 = false := by
  decide +kernel

example : verifier (bitEncode (inst 4), bitEncode clash) = false := by
  decide +kernel

-- A gap between the operations of `A` breaks the no-wait condition; only the check of the row of
-- `A` fails.
private abbrev gap : Witness := ([(0, 3, [(1, 0), (2, 2)]), (3, 2, [(1, 1)])], 5)

example : jobRow jobA (0, 3, [(1, 0), (2, 2)]) = false ∧ jobRow jobB (3, 2, [(1, 1)]) = true ∧
    totalsOk gap.1 gap.2 = true ∧ apart gap.1 = true := by
  decide +kernel

example : verifier (bitEncode (inst 5), bitEncode gap) = false := by
  decide +kernel

-- Slots of `A` on the wrong machines follow each other correctly, but do not match the machines of
-- the operations.
private abbrev swapped : Witness := ([(0, 2, [(2, 0), (1, 1)]), (2, 3, [(1, 2)])], 5)

example : jobRow jobA (0, 2, [(2, 0), (1, 1)]) = false ∧ jobRow jobB (2, 3, [(1, 2)]) = true ∧
    totalsOk swapped.1 swapped.2 = true ∧ apart swapped.1 = true := by
  decide +kernel

example : verifier (bitEncode (inst 5), bitEncode swapped) = false := by
  decide +kernel

-- A job on machine `2` released at time `1` cannot start at time `0`; the same row passes when the
-- job is released at time `0`, so only the release date rejects it.
example : jobRow ([(1, 2)], 1) (2, 1, [(2, 0)]) = false ∧
    jobRow ([(1, 2)], 0) (2, 1, [(2, 0)]) = true := by
  decide +kernel

example : verifier (bitEncode (([jobA, ([(1, 2)], 1)], 3) :
      TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance),
    bitEncode (([(0, 2, [(1, 0), (2, 1)]), (2, 1, [(2, 0)])], 3) : Witness)) = false := by
  decide +kernel

-- A wrong running sum is rejected by `totalsOk` alone.
private abbrev badSum : Witness := ([(0, 2, [(1, 0), (2, 1)]), (3, 2, [(1, 1)])], 5)

example : (((inst 5).1.zip badSum.1).all fun p => jobRow p.1 p.2) = true ∧
    totalsOk badSum.1 badSum.2 = false ∧ apart badSum.1 = true := by
  decide +kernel

example : verifier (bitEncode (inst 5), bitEncode badSum) = false := by
  decide +kernel

-- Sums starting at `1` instead of `0` pass `totalsOk` and the other checks, and are rejected.
private abbrev badStart : Witness := ([(1, 2, [(1, 0), (2, 1)]), (3, 2, [(1, 1)])], 5)

example : (((inst 5).1.zip badStart.1).all fun p => jobRow p.1 p.2) = true ∧
    totalsOk badStart.1 badStart.2 = true ∧ apart badStart.1 = true := by
  decide +kernel

example : verifier (bitEncode (inst 5), bitEncode badStart) = false := by
  decide +kernel

-- A job with two consecutive operations on machine `1` is not well formed.
example : verifier (bitEncode (([([(1, 1), (1, 1)], 0)], 2) :
      TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance),
    bitEncode (([(0, 2, [(1, 0), (1, 1)])], 2) : Witness)) = false := by
  decide +kernel

-- A certificate that does not decode is rejected.
example : verifier (bitEncode (inst 4), [true]) = false := by
  decide +kernel

example : twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec ∈ Cslib.Complexity.NP :=
  twoMachineUnitNoWaitJobShopReleaseTotalCompletion_mem_NP

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletion
