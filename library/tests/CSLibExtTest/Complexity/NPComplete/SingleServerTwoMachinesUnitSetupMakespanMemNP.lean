/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespanMemNP
import Mathlib.Data.Fin.VecNotation

/-! # TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, makespan, belongs to NP: instances

A yes-instance and two decodable no-instances through the decision problem. -/

namespace CSLibExtTest.Complexity.NPComplete
namespace SingleServerTwoMachinesUnitSetupMakespanMemNP

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespan
open MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan
  (IsSingleServerSchedule)

/-! Unit setups and jobs of processing times `2` and `3`. Job `1` is set up on machine `0` during
`[0, 1)` and done at `4`; job `0` waits for the server, is set up on machine `1` during `[1, 2)`
and is done at `4`. The job of processing time `3` is done at `1 + 3 = 4` at the earliest, so no
schedule is done by `3`. -/

-- A yes-instance: the bound `4`.
example : singleServerTwoMachinesUnitSetupMakespanDec
    (bitEncode ((1 : ℕ), [2, 3], (4 : ℕ))) = true := by
  simp only [singleServerTwoMachinesUnitSetupMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨trivial, rfl⟩, ![1, 0], ![1, 0], by unfold IsSingleServerSchedule; decide, by decide⟩

-- A decodable no-instance: the bound `3`.
example : singleServerTwoMachinesUnitSetupMakespanDec
    (bitEncode ((1 : ℕ), [2, 3], (3 : ℕ))) = false := by
  simp only [singleServerTwoMachinesUnitSetupMakespanDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, μ, t, -, hK⟩
  have h₁ : t 1 + 1 + 3 ≤ 3 := hK 1
  omega

-- A decodable no-instance: the setup time `2`, even with the bound `10`.
example : singleServerTwoMachinesUnitSetupMakespanDec
    (bitEncode ((2 : ℕ), [2, 3], (10 : ℕ))) = false := by
  simp only [singleServerTwoMachinesUnitSetupMakespanDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨⟨-, h⟩, -⟩
  exact absurd h (by decide)

#print axioms singleServerTwoMachinesUnitSetupMakespan_mem_NP

end SingleServerTwoMachinesUnitSetupMakespanMemNP
end CSLibExtTest.Complexity.NPComplete
