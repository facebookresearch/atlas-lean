/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.JobSequencingWithProcessingTimesMemNP

/-!
# JOB SEQUENCING WITH DEADLINES, PROCESSING TIMES, AND PROFITS belongs to NP: tests

The theorem in the form stated for the problem; the raw check on an instance with three jobs, which
accepts the entries of two feasible orders and rejects a missed deadline, a wrong running sum, a
profit below the bound, a repeated job and an index out of range; the certificate without entries,
accepted exactly when the bound is `0`; and a job index written as a non-canonical bit string,
which the check rejects although the multiplicity check alone would not catch the repetition it
hides.
-/

namespace CSLibExtTest.Complexity.NPComplete.JobSequencingWithProcessingTimesMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.JobSequencingWithProcessingTimes

-- The theorem, in the form stated for the problem.
example : jobSequencingWithProcessingTimesDec ∈ Cslib.Complexity.NP :=
  jobSequencingWithProcessingTimes_mem_NP

-- Three jobs `(p, d, w)`: `(2, 2, 3)`, `(1, 3, 2)` and `(3, 4, 4)`, with profit bound `5`.
private abbrev three : JobSequencingWithProcessingTimesInstance :=
  ([(2, 2, 3), (1, 3, 2), (3, 4, 4)], 5)

-- The orders `[0, 1]` (completion times `2` and `3`, profit `5`) and `[1, 2]` (completion times
-- `1` and `4`, profit `6`) are feasible, and their entries pass.
example : entries three.1 0 0 [0, 1] = [(0, 2, 3), (1, 3, 5)] := by decide

example : checkRaw (bitEncode three) (bitEncode (entries three.1 0 0 [0, 1])) = true := by
  decide +kernel

example : checkRaw (bitEncode three) (bitEncode (entries three.1 0 0 [1, 2])) = true := by
  decide +kernel

-- In the order `[1, 0]`, job `0` completes at `3`, after its deadline `2`.
example : checkRaw (bitEncode three) (bitEncode (entries three.1 0 0 [1, 0])) = false := by
  decide +kernel

-- A wrong running sum: job `1` after job `0` completes at `3`, not `4`.
example : checkRaw (bitEncode three)
    (bitEncode ([(0, 2, 3), (1, 4, 5)] : List (ℕ × ℕ × ℕ))) = false := by
  decide +kernel

-- Job `0` alone has profit `3`, below the bound `5`.
example : checkRaw (bitEncode three) (bitEncode (entries three.1 0 0 [0])) = false := by
  decide +kernel

-- Job `1` twice: the sums are right, but the indices repeat.
example : checkRaw (bitEncode three) (bitEncode (entries three.1 0 0 [1, 1])) = false := by
  decide +kernel

-- Index `3` names no job.
example : checkRaw (bitEncode three) (bitEncode (entries three.1 0 0 [0, 3])) = false := by
  decide +kernel

-- The certificate without entries passes exactly when the bound is `0`.
example : checkRaw (bitEncode (([(5, 1, 1)], 0) : JobSequencingWithProcessingTimesInstance))
    [] = true := by
  decide +kernel

example : checkRaw (bitEncode three) [] = false := by
  decide +kernel

-- Job `(0, 0, 5)`, which takes no time, twice reaches the bound `10`. The bit strings
-- `[false, true]` and `[false]` both read as the index `2`, but only the first is canonical.
private abbrev zeroJob : JobSequencingWithProcessingTimesInstance :=
  ([(1, 1, 1), (1, 1, 1), (0, 0, 5)], 10)

example : decodeNat [false] = 2 ∧ encodeNat 2 = [false, true] := by
  decide

-- The entries `(2, 0, 5)` and `(2, 0, 10)`, with the index written once in each way.
private def twice : List Bool :=
  delimit (delimit [false, true] ++ delimit [] ++ encodeNat 5) ++
    delimit (delimit [false] ++ delimit [] ++ encodeNat 10)

-- The index fields differ as bit strings, so the multiplicity check passes on them, and the
-- running sums are right; the check rejects the certificate because `[false]` is not canonical.
example : Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (indexFields twice)
    [true, true] = true := by
  decide +kernel

example : Cslib.Complexity.PolynomialEncoding.FrameLoop.all2 linkOk (bitEncode zeroJob)
    (delimit [] ++ twice) (twice ++ delimit []) = true := by
  decide +kernel

example : checkRaw (bitEncode zeroJob) twice = false := by
  decide +kernel

end CSLibExtTest.Complexity.NPComplete.JobSequencingWithProcessingTimesMemNP
