/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DVectorCoveringSatDecPolyManyOneRedDVectorCovering
import CSLibExt.Computability.Complexity.Karp.PartitionComplete

namespace CSLibExtTest.Complexity.NPComplete.DVectorCoveringSatDecPolyManyOneRedDVectorCovering

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open DVectorCovering

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec dVectorCoveringDec :=
  satDec_polyManyOneRed_dVectorCovering

-- Two covers each use one copy of each of the fractional entries.
example : dVectorCoveringDec (reduce (bitEncode ([1, 2, 1, 2] : List ℕ))) = true := by
  rw [← reduce_correct, Partition.partitionDec_bitEncode]
  exact ⟨[1, 2], by decide, by decide⟩

-- Three entries of size two cannot split into two groups of sum three.
example : dVectorCoveringDec (reduce (bitEncode ([2, 2, 2] : List ℕ))) = false := by
  rw [← reduce_correct, Bool.eq_false_iff, Ne, Partition.partitionDec_bitEncode]
  rintro ⟨s, hs, he⟩
  have evenSum {l : List ℕ} (hl : ∀ a ∈ l, a = 2) : l.sum = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.sum_cons, List.length_cons, hl a (by simp),
        ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
      omega
  have h := evenSum (fun a ha => by simpa using hs.subset ha)
  simp at he
  omega

-- A zero total is accepted without using a zero denominator.
example : dVectorCoveringDec (reduce (bitEncode ([0, 0] : List ℕ))) = true := by
  rw [← reduce_correct, Partition.partitionDec_bitEncode]
  exact ⟨[], List.nil_sublist _, rfl⟩

-- A truncated list frame is rejected.
example : dVectorCoveringDec (reduce [true]) = false := by
  rw [← reduce_correct]
  rfl

end CSLibExtTest.Complexity.NPComplete.DVectorCoveringSatDecPolyManyOneRedDVectorCovering
