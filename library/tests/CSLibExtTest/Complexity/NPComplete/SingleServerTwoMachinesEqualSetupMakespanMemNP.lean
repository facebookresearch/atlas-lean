/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespanMemNP
import all CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespanMemNP
import Mathlib.Data.Fin.VecNotation

/-! # TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal setups, makespan, belongs to NP: instances

A yes-instance and a decodable no-instance through the decision problem, the verifier and the
check on the certificate of a schedule, and the check on four bad certificates. -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-! Setup time `3` and jobs of processing times `1` and `2`. Job `0` is set up on machine `0`
during `[0, 3)` and done at `4`; job `1` waits for the server, is set up on machine `1` during
`[3, 6)` and is done at `8`. Whichever setup comes second starts at `3` or later, so no schedule
is done by `6`. -/

-- A yes-instance: the bound `8`.
example : singleServerTwoMachinesEqualSetupMakespanDec
    (bitEncode ((3 : ℕ), [1, 2], (8 : ℕ))) = true := by
  simp only [singleServerTwoMachinesEqualSetupMakespanDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  exact ⟨trivial, ![0, 1], ![0, 3], by unfold IsSingleServerSchedule; decide, by decide⟩

-- A decodable no-instance: the bound `6`.
example : singleServerTwoMachinesEqualSetupMakespanDec
    (bitEncode ((3 : ℕ), [1, 2], (6 : ℕ))) = false := by
  simp only [singleServerTwoMachinesEqualSetupMakespanDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, μ, t, ⟨hs, -⟩, hK⟩
  have h₀ : t 0 + 3 + 1 ≤ 6 := hK 0
  have h₁ : t 1 + 3 + 2 ≤ 6 := hK 1
  have hd : Disjoint (Finset.Ico (t 0) (t 0 + 3)) (Finset.Ico (t 1) (t 1 + 3)) := hs 0 1 (by decide)
  -- The later of the two setup starts lies in both setup intervals.
  rcases le_total (t 0) (t 1) with h | h
  · exact Finset.disjoint_left.mp hd (Finset.mem_Ico.2 ⟨h, by omega⟩)
      (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
  · exact Finset.disjoint_left.mp hd (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
      (Finset.mem_Ico.2 ⟨h, by omega⟩)

-- The certificate of the schedule above passes the check, and so does its raw form.
example : check (3, [1, 2], 8) ([(false, 0, 3, 4), (true, 3, 6, 8)], [[], [true]]) = true := by
  decide

example : verify (bitEncode ((3 : ℕ), [1, 2], (8 : ℕ)),
    bitEncode (([(false, 0, 3, 4), (true, 3, 6, 8)], [[], [true]]) :
      List Row × List (List Bool))) = true := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    checkRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

-- Overlapping setups, `[0, 3)` and `[2, 5)`, fail.
example : check (3, [1, 2], 8) ([(false, 0, 3, 4), (true, 2, 5, 7)], [[], [true]]) = false := by
  decide

-- Two jobs on the same machine with overlapping intervals `[0, 4)` and `[3, 8)` fail.
example : check (3, [1, 2], 8) ([(true, 0, 3, 4), (true, 3, 6, 8)], [[], [true]]) = false := by
  decide

-- Equal tags would let a row skip the pair checks, so they fail.
example : check (3, [1, 2], 8) ([(false, 0, 3, 4), (true, 0, 3, 5)], [[], []]) = false := by
  decide

-- A completion past the bound fails.
example : check (3, [1, 2], 7) ([(false, 0, 3, 4), (true, 3, 6, 8)], [[], [true]]) = false := by
  decide

#print axioms singleServerTwoMachinesEqualSetupMakespan_mem_NP

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan

end
