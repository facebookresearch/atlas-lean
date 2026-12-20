/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwoMemNP

/-!
# Tests of the verifier for TRAVELING SALESMAN with distances 1 and 2

Check the closing edge, the singleton tour, the auxiliary lists, and the distinction between
malformed and noncanonical inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.TravelingSalesmanDistancesOneTwoMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open TravelingSalesmanDistancesOneTwo

example : travelingSalesmanDistancesOneTwoDec ∈ Cslib.Complexity.NP :=
  travelingSalesmanDistancesOneTwo_mem_NP

private def instanceTwo (b : ℕ) : Tsp.TspInstance := (2, [[0, 2], [2, 0]], b)

private def instanceBits (b : ℕ) := bitEncode (instanceTwo b)

private def certTwo : Certificate := ([0, 1], [1, 0], [[0, 0], [0, 0]])

private def witness := bitEncode certTwo

-- Both the outward and return edges cost two.
private theorem roundTrip : verify (instanceBits 4, witness) = true := by
  unfold instanceBits witness
  rw [verify_iff (bitDecode_bitEncode (instanceTwo 4)) (bitDecode_bitEncode certTwo)]
  unfold WellFormed Tsp.WellFormed
  decide

example : verify (instanceBits 3, witness) = false := by
  unfold instanceBits witness
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode (instanceTwo 3))
    (bitDecode_bitEncode certTwo)]
  rintro ⟨-, -, -, -, -, h⟩
  exact (by decide : ¬ (certTwo.2.2.flatten.length ≤ 3)) h

-- Understating the return cost cannot make a bound of three suffice.
example : verify (instanceBits 3,
    bitEncode (([0, 1], [1, 0], [[0, 0], [0]]) : Certificate)) = false := by decide +kernel

-- Neither the loop indices nor the tour can repeat a city.
example : verify (instanceBits 4,
    bitEncode (([0, 0], [1, 0], [[0, 0], [0, 0]]) : Certificate)) = false := by decide +kernel
example : verify (instanceBits 4,
    bitEncode (([0, 1], [1, 1], [[], []]) : Certificate)) = false := by decide +kernel

example : verify (bitEncode ((1, [[0]], 1) : Tsp.TspInstance),
    bitEncode (([0], [0], [[]]) : Certificate)) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed Tsp.WellFormed
  decide

-- The decoder also reads the single false bit as the number two.
private def noncanonical := delimit [false] ++ bitEncode (([[0, 2], [2, 0]], 4) : List (List ℕ) × ℕ)

example : verify (noncanonical, witness) = true := by
  have h : bitDecode noncanonical = some (instanceTwo 4) := by decide
  exact (verify_iff h (bitDecode_bitEncode certTwo)).mpr
    ((verify_iff (bitDecode_bitEncode (instanceTwo 4)) (bitDecode_bitEncode certTwo)).mp roundTrip)

example : verify ([true], witness) = false := by decide +kernel

-- A tour of the stated cost does not excuse an asymmetric or out-of-range matrix.
example : verify (bitEncode ((2, [[0, 1], [2, 0]], 3) : Tsp.TspInstance),
    bitEncode (([0, 1], [1, 0], [[0, 0], [0]]) : Certificate)) = false := by decide +kernel

example : verify (bitEncode ((2, [[0, 3], [3, 0]], 6) : Tsp.TspInstance),
    bitEncode (([0, 1], [1, 0], [[0, 0, 0], [0, 0, 0]]) : Certificate)) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.TravelingSalesmanDistancesOneTwoMemNP
