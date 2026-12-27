/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardinessMemNP

/-!
# UNBOUNDED PARALLEL-BATCHING WEIGHTED TARDINESS: NP membership tests

The tests use the membership theorem and run the polynomial-time filter on real encodings: it
keeps an instance whose release dates are all `0`, and drops one with a release date `1` and a
malformed bit string. The decision problem rejects the dropped instance. The base problem's
verifier is tested in its own test module.
-/

namespace CSLibExtTest.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardinessMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardiness
open MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardiness
  (UnboundedParallelBatchingReleaseWeightedTardinessInstance)

/-- UNBOUNDED PARALLEL-BATCHING WEIGHTED TARDINESS belongs to NP. -/
example : unboundedParallelBatchingWeightedTardinessDec ∈ Cslib.Complexity.NP :=
  unboundedParallelBatchingWeightedTardiness_mem_NP

/-- Two jobs, both released at time `0`. -/
private abbrev released : UnboundedParallelBatchingReleaseWeightedTardinessInstance :=
  ([(1, 0, 1, 2), (2, 0, 0, 1)], 3)

/-- One job released at time `1`. -/
private abbrev late : UnboundedParallelBatchingReleaseWeightedTardinessInstance :=
  ([(1, 1, 0, 0)], 0)

/-- The filter keeps an instance whose release dates are all `0`. -/
example : restrict (bitEncode released) = bitEncode released := by decide

/-- The filter sends an instance with a release date `1` to `[]`. -/
example : restrict (bitEncode late) = [] := by decide

/-- The filter drops a bit string that decodes to no instance. -/
example : restrict [true] = [] := by decide

/-- An instance with a release date `1` is a no-instance. -/
example : unboundedParallelBatchingWeightedTardinessDec (bitEncode late) = false := by
  simp [unboundedParallelBatchingWeightedTardinessDec, bitDecode_bitEncode, WellFormed]

end CSLibExtTest.Complexity.NPComplete.UnboundedParallelBatchingWeightedTardinessMemNP
