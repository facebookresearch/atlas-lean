/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobsMemNP

/-! # Testing the serial-batching verifier for weighted late jobs -/

namespace MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs

open MetaMathlibExt.BitstringEncoding

example : serialBatchingWeightedLateJobsDec ∈ Cslib.Complexity.NP :=
  serialBatchingWeightedLateJobs_mem_NP

private theorem verify_iff (i : Inst) (c : Cert) :
    verify (bitEncode i, bitEncode c) = true ↔ Accept i c := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  exact check_iff (bitDecode_bitEncode i) (bitDecode_bitEncode c)

private def sample (k : ℕ) : Inst := ((1, [(1, 3), (0, 2), (1, 5)], k), [1, 2, 3])

-- The zero-length job shares the first batch's completion time and is exactly on time.
private def twoBatches : Cert :=
  ([(0, 2, 1, (1, 3), [1, 0, 0]), (0, 2, 2, (0, 2), [1, 0, 0]),
    (2, 4, 3, (1, 5), [0, 0, 1])], 8, [3, 0, 5])

example : verify (bitEncode (sample 8), bitEncode twoBatches) = true := by
  rw [verify_iff]
  unfold Accept Valid
  decide

example : verify (bitEncode (sample 7), bitEncode twoBatches) ≠ true := by
  rw [Ne, verify_iff]
  unfold Accept Valid
  decide

-- Moving the last setup one unit earlier would save a penalty, but overlaps the first batch.
private def overlap : Cert :=
  ([(0, 2, 1, (1, 3), [1, 0, 0]), (0, 2, 2, (0, 2), [1, 0, 0]),
    (1, 3, 3, (1, 5), [0, 0, 1])], 3, [3, 0, 0])

example : verify (bitEncode (sample 3), bitEncode overlap) ≠ true := by
  rw [Ne, verify_iff]
  unfold Accept Valid
  decide

example : verify (bitEncode (((1, [], 0), []) : Inst), bitEncode (([], 0, []) : Cert)) = true := by
  rw [verify_iff]
  unfold Accept Valid
  decide

example (w : List Bool) : verify ([], w) = false := by rfl

end MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedLateJobs
