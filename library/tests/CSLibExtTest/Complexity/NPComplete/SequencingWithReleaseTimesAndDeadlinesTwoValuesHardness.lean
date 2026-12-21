/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValuesHardness

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues

open BitstringEncoding

-- The same polynomial map accepts repeated weights and zero entries, but rejects an odd
-- total and a truncated frame. In particular the empty input is not a decoding failure.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    sequencingWithReleaseTimesAndDeadlinesTwoValuesDec (f []) = true ∧
    sequencingWithReleaseTimesAndDeadlinesTwoValuesDec (f (bitEncode ([1, 0, 1] : List ℕ))) = true ∧
    sequencingWithReleaseTimesAndDeadlinesTwoValuesDec (f (bitEncode ([1] : List ℕ))) = false ∧
    sequencingWithReleaseTimesAndDeadlinesTwoValuesDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := partitionDec_polyManyOneRed_sequencingWithReleaseTimesAndDeadlinesTwoValues
  refine ⟨f, hf, ?_⟩
  simp only [← h, Partition.partitionDec, bitDecode_bitEncode]
  have hnil : bitDecode (α := List ℕ) [] = some [] := rfl
  have hbad : bitDecode (α := List ℕ) [true] = none := rfl
  have h0 : Partition.PartitionFeasible [] := ⟨[], .slnil, rfl⟩
  have h1 : Partition.PartitionFeasible [1, 0, 1] :=
    ⟨[1], (List.nil_sublist _).cons_cons 1, rfl⟩
  have hn : ¬Partition.PartitionFeasible [1] := by
    rintro ⟨s, -, hs⟩
    simp only [List.sum_cons, List.sum_nil] at hs
    omega
  simp [hnil, hbad, h0, h1, hn]

end MetaMathlibExt.Complexity.NPComplete.SequencingWithReleaseTimesAndDeadlinesTwoValues
