/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletionMemNP
import CSLibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopMemNP

/-!
# Tests for the two-machine multipurpose unit job shop with release dates in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletionMemNP

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletion
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeJobShopThreeJobs (IsMPMJobShopSchedule
  MPMWellFormed)
open MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop (Covers_iff)

example : multiPurposeUnitJobShopReleaseWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  multiPurposeUnitJobShopReleaseWeightedCompletion_mem_NP

-- Job `0` has one operation that may run on either machine; job `1` has an operation on
-- machine `1` and then one on machine `2`. The release dates are `0` and `1`, the weights `1`
-- and `2`, and `m` and `K` are the number of machines and the bound.
local notation "shop" m:max K:max =>
  (((m, [[(1, [1, 2])], [(1, [1]), (1, [2])]], K), [(0, 1), (1, 2)]) :
    MultiPurposeUnitJobShopReleaseWeightedCompletionInstance)

-- The verifier, through `check_iff`, on an encoded certificate: a list of indices, a table of
-- machines and start times, and the rows of the jobs.
private theorem verify_iff (i : MultiPurposeUnitJobShopReleaseWeightedCompletionInstance)
    (ns : List ℕ) (T : List (List (ℕ × ℕ))) (js : List (ℕ × ℕ)) :
    verify (bitEncode i, bitEncode (ns, T, js)) = true ↔ check (bitEncode i)
      (delimit (bitEncode ns) ++ (delimit (bitEncode T) ++ bitEncode js)) = true := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
  rfl

private theorem decode_indices (ns : List ℕ) (T : List (List (ℕ × ℕ))) (js : List (ℕ × ℕ)) :
    bitDecode (firstFrame (delimit (bitEncode ns) ++ (delimit (bitEncode T) ++ bitEncode js))) =
      some ns := by
  simp

private theorem decode_table (ns : List ℕ) (T : List (List (ℕ × ℕ))) (js : List (ℕ × ℕ)) :
    bitDecode (firstFrame (afterFrame (delimit (bitEncode ns) ++
      (delimit (bitEncode T) ++ bitEncode js)))) = some T := by
  simp

-- Job `0` runs on machine `2` at time `0` and job `1` at times `1` and `2`, so the jobs complete
-- at `1` and `3` and the total weighted completion time is `1 · 1 + 2 · 3 = 7`.
example : verify (bitEncode (shop 2 7),
    bitEncode (([0, 1, 2], [[(2, 0)], [(1, 1), (2, 2)]], [(1, 7), (3, 6), (0, 0)]) :
      List ℕ × List (List (ℕ × ℕ)) × List (ℕ × ℕ))) = true := by
  rw [verify_iff, check_iff (bitDecode_bitEncode _) (decode_indices _ _ _)
    (decode_table _ _ _)]
  simp only [afterFrame_delimit, Covers_iff]
  refine ⟨by unfold WellFormed MPMWellFormed; decide +kernel, by decide +kernel,
    .cons rfl (.cons rfl .nil), by unfold IsMPMJobShopSchedule; decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

-- The same certificate exceeds the bound `6`.
example : verify (bitEncode (shop 2 6),
    bitEncode (([0, 1, 2], [[(2, 0)], [(1, 1), (2, 2)]], [(1, 7), (3, 6), (0, 0)]) :
      List ℕ × List (List (ℕ × ℕ)) × List (ℕ × ℕ))) = false := by
  rw [Bool.eq_false_iff, Ne, verify_iff, check_iff (bitDecode_bitEncode _) (decode_indices _ _ _)
    (decode_table _ _ _)]
  simp only [afterFrame_delimit]
  exact fun h => absurd h.2.2.2.2.2.2 (by decide +kernel)

-- Moving job `0` to machine `1` at time `1` overlaps the first operation of job `1`.
example : verify (bitEncode (shop 2 10),
    bitEncode (([0, 1, 2], [[(1, 1)], [(1, 1), (2, 2)]], [(2, 8), (3, 6), (0, 0)]) :
      List ℕ × List (List (ℕ × ℕ)) × List (ℕ × ℕ))) = false := by
  rw [Bool.eq_false_iff, Ne, verify_iff, check_iff (bitDecode_bitEncode _) (decode_indices _ _ _)
    (decode_table _ _ _)]
  exact fun h => absurd h.2.2.2.1 (by unfold IsMPMJobShopSchedule; decide +kernel)

-- Starting job `1` at time `0` violates its release date.
example : verify (bitEncode (shop 2 7),
    bitEncode (([0, 1, 2], [[(2, 0)], [(1, 0), (2, 1)]], [(1, 5), (2, 4), (0, 0)]) :
      List ℕ × List (List (ℕ × ℕ)) × List (ℕ × ℕ))) = false := by
  rw [Bool.eq_false_iff, Ne, verify_iff, check_iff (bitDecode_bitEncode _) (decode_indices _ _ _)
    (decode_table _ _ _)]
  simp only [afterFrame_delimit]
  exact fun h => absurd h.2.2.2.2.1 (by decide +kernel)

-- An instance with three machines is malformed.
example : verify (bitEncode (shop 3 7),
    bitEncode (([0, 1, 2], [[(2, 0)], [(1, 1), (2, 2)]], [(1, 7), (3, 6), (0, 0)]) :
      List ℕ × List (List (ℕ × ℕ)) × List (ℕ × ℕ))) = false := by
  rw [Bool.eq_false_iff, Ne, verify_iff, check_iff (bitDecode_bitEncode _) (decode_indices _ _ _)
    (decode_table _ _ _)]
  exact fun h => absurd h.1 (by unfold WellFormed MPMWellFormed; decide +kernel)

-- The empty bit string encodes no instance.
example : verify ([], []) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopReleaseWeightedCompletionMemNP
