/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardinessMemNP

/-! # Tests for the equal-processing-time weighted tardiness verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardiness

open BitstringEncoding

example : equalProcessingTimeReleaseWeightedTardinessDec ∈ Cslib.Complexity.NP :=
  equalProcessingTimeReleaseWeightedTardiness_mem_NP

-- Empty job list, and a failed input decode with the same certificate.
example : verify (bitEncode ((1, [], 0) : Inst)) (certificate 0 id id) = true := by decide
example : verify [] (certificate 0 id id) = false := by decide

-- Release at 1, finish at 3, due at 2, weight 3: the exact prefix cost is 3.
private def oneJob := bitEncode ((2, [(1, 2, 3)], 3) : Inst)

example : verify oneJob (certificate 1 (fun _ => 1) (3 * ·)) = true := by decide
example : verify oneJob (certificate 1 (fun _ => 1) (2 * ·)) = false := by decide
example : verify oneJob (certificate 1 (fun _ => 0) (fun _ => 0)) = false := by decide
example : verify oneJob (certificate 0 id id) = false := by decide

-- The noncanonical payload [false] also decodes to processing time 2.
example : verify (delimit [false] ++ bitEncode (([(1, 2, 3)], 3) : List (ℕ × ℕ × ℕ) × ℕ))
    (certificate 1 (fun _ => 1) (3 * ·)) = true := by decide

-- Neither a zero processing time nor a zero weight is allowed.
example : verify (bitEncode ((0, [], 0) : Inst)) (certificate 0 id id) = false := by decide
example : verify (bitEncode ((1, [(0, 1, 0)], 0) : Inst))
    (certificate 1 (fun _ => 0) (fun _ => 0)) = false := by decide

-- Identical jobs must still occupy distinct, non-overlapping intervals.
private def twins := bitEncode ((2, [(0, 4, 1), (0, 4, 1)], 0) : Inst)

example : verify twins (certificate 2 (2 * ·) (fun _ => 0)) = true := by decide
example : verify twins (certificate 2 id (fun _ => 0)) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardiness
