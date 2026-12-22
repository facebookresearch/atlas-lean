/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SerialBatchingTotalTardinessMemNP

/-!
# Tests for the serial-batching total tardiness verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.SerialBatchingTotalTardinessMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness

example : serialBatchingTotalTardinessDec ∈ Cslib.Complexity.NP :=
  serialBatchingTotalTardiness_mem_NP

private def input (k : ℕ) :=
  bitEncode ((1, [(1, 1), (2, 6)], k) : SerialBatchingTotalTardinessInstance)

-- One setup, both jobs finish at 4. Only the first job is late, by three units.
private def together : Certificate :=
  ([((1, 1), 0, [1, 2]), ((2, 6), 0, [1, 2])], [3, 0])

example : verify (input 3, bitEncode together) = true := by decide +kernel
example : verify (input 2, bitEncode together) = false := by decide +kernel

-- Separate batches finish at 2 and 5. Starting the second at 1 would overlap the first.
private def apart (s : ℕ) : Certificate :=
  ([((1, 1), 0, [1, 0]), ((2, 6), s, [0, 2])], [1, 0])

example : verify (input 1, bitEncode (apart 2)) = true := by decide +kernel
example : verify (input 1, bitEncode (apart 1)) = false := by decide +kernel

-- Reporting separate processing times despite equal starts cannot hide tardiness.
example : verify (input 1, bitEncode (apart 0)) = false := by decide +kernel

-- A second batch delayed until 5 is two units late as well. Each allowance fits 2,
-- but the sum needs a budget of 3.
private def delayed : Certificate := ((apart 5).1, [1, 2])

example : verify (input 2, bitEncode delayed) = false := by decide +kernel
example : verify (input 3, bitEncode delayed) = true := by decide +kernel

-- A noncanonical encoding of the bound 4 has just two zero bits.
private def raw := delimit (bitEncode (1 : ℕ)) ++
  (delimit (bitEncode ([(1, 1), (2, 6)] : List (ℕ × ℕ))) ++ [false, false])

example : raw ≠ input 4 := by decide +kernel
example : verify (raw, bitEncode together) = true := by decide +kernel

-- Empty job list, zero setup, and malformed encodings.
private def emptyInput (s : ℕ) := bitEncode ((s, [], 0) : SerialBatchingTotalTardinessInstance)
private def emptyWitness := bitEncode (([], []) : Certificate)

example : verify (emptyInput 1, emptyWitness) = true := by decide +kernel
example : verify (emptyInput 0, emptyWitness) = false := by decide +kernel
example : verify ([], emptyWitness) = false := by decide +kernel
example : verify (emptyInput 1, []) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.SerialBatchingTotalTardinessMemNP
