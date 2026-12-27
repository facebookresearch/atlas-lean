/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessorsHardness

/-! # Tests of the reduction from SAT to MULTIPROCESSOR SCHEDULING with two processors -/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessors

open BitstringEncoding Partition
open Computability (encodeNat)

-- A zero item still becomes a task of positive length, there are two processors, and the
-- deadline is `D = 4 * 2 - 1`.
example : inst 4 1 [2, 0] = ([9, 1], 2, 7) := rfl

-- The empty item list keeps a positive deadline.
example : inst 2 0 [] = ([], 2, 1) := rfl

-- The bit writers give `2 ^ 3 * 3 + 1`, `2 ^ 3 * 0 + 1` and `2 ^ 8 * (5 + 1) - 1`.
example : itemBits [false, false] (encodeNat 3) = encodeNat 25 := by decide +kernel
example : itemBits [false, false] (encodeNat 0) = encodeNat 1 := by decide +kernel
example : deadlineBits (delimit (encodeNat 5)) = encodeNat 1535 := by decide +kernel

-- The whole map on a small input: doubled items `[2, 0]`, target `1`.
example : writer (reduceToSubsetSum (bitEncode ([1, 0] : List ℕ))) =
    bitEncode (inst (2 ^ ((Cslib.Complexity.Karp.encodeSS [2, 0] 1).length + 1)) 1 [2, 0]) := by
  simp only [reduceToSubsetSum, bitDecode_bitEncode, writer_spec]
  rfl

-- The empty PARTITION instance, a balanced pair, an odd total and a truncated frame.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    multiprocessorSchedulingTwoProcessorsDec (f []) = true ∧
    multiprocessorSchedulingTwoProcessorsDec (f (bitEncode ([1, 1] : List ℕ))) = true ∧
    multiprocessorSchedulingTwoProcessorsDec (f (bitEncode ([1] : List ℕ))) = false ∧
    multiprocessorSchedulingTwoProcessorsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := partitionDec_polyManyOneRed
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h]
    exact (partitionDec_bitEncode []).mpr ⟨[], .slnil, rfl⟩
  · rw [← h]
    exact (partitionDec_bitEncode [1, 1]).mpr ⟨[1], (List.Sublist.refl [1]).cons 1, rfl⟩
  · rw [← h]
    rw [Bool.eq_false_iff]
    intro hx
    obtain ⟨s, -, hs⟩ := (partitionDec_bitEncode [1]).mp hx
    simp only [List.sum_cons, List.sum_nil] at hs
    omega
  · rw [← h]
    have bad : bitDecode (α := List ℕ) [true] = none := rfl
    simp [partitionDec, bad]

-- An unbalanced three-item instance with an even total.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    multiprocessorSchedulingTwoProcessorsDec (f (bitEncode ([3, 1, 2] : List ℕ))) = true := by
  obtain ⟨f, hf, h⟩ := partitionDec_polyManyOneRed
  refine ⟨f, hf, ?_⟩
  rw [← h]
  exact (partitionDec_bitEncode [3, 1, 2]).mpr
    ⟨[3], (List.nil_sublist [1, 2]).cons_cons 3, rfl⟩

-- The undecodable source string maps to an undecodable target string.
example : multiprocessorSchedulingTwoProcessorsDec [] = false := rfl

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorSchedulingTwoProcessors
