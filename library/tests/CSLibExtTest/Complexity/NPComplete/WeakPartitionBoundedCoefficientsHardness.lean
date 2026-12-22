/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficientsHardness

namespace MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients

open BitstringEncoding Partition

-- A single polynomial-time map must handle empty input, zeros, equal occurrences,
-- a noncanonical encoding of the singleton [2], and truncated framing.
example (K : ℕ) (hk : 1 ≤ K) :
    ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
      weakPartitionBoundedCoefficientsDec K (f []) = true ∧
      weakPartitionBoundedCoefficientsDec K (f (bitEncode ([0, 3, 3] : List ℕ))) = true ∧
      weakPartitionBoundedCoefficientsDec K (f [true, false, false]) = false ∧
      weakPartitionBoundedCoefficientsDec K (f [true]) = false := by
  obtain ⟨f, hf, he⟩ := partitionDec_polyManyOneRed_weakPartitionBoundedCoefficients K hk
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩ <;> rw [← he]
  · exact (partitionDec_bitEncode []).mpr ⟨[], .slnil, rfl⟩
  · exact (partitionDec_bitEncode _).mpr
      ⟨[3], ((List.Sublist.refl [3]).cons 3).cons 0, by decide⟩
  · have hd : bitDecode (α := List ℕ) [true, false, false] = some [2] := rfl
    have hn : ¬ PartitionFeasible [2] := by
      rintro ⟨s, hs, h⟩
      simp [List.sublist_cons_iff] at hs
      rcases hs with rfl | rfl <;> simp at h
    simp [partitionDec, hd, hn]
  · have hd : bitDecode (α := List ℕ) [true] = none := rfl
    simp [partitionDec, hd]

end MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients
