/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.OrderedScaffoldOrientationCircularMachine
public import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-!
# NP-hardness of orienting ordered scaffolds

The reduction from INDEPENDENT-SET to circular OOS also works for unrestricted OOS.
The two decision problems need not agree on arbitrary inputs, but they agree on every
output of `reduceCircOOS`: it is either the empty bit string, rejected by both, or the
encoding of an instance whose assembly is circular by construction.
-/

public section

namespace WantedExt.Biology.ComputationalBiology.OrderedScaffoldOrientationWanted

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
open CircularReduction MetaMathlibExt.BitstringEncoding

/-- **NP-hardness of the orientation of ordered scaffolds problem.** The decision problem
`oosDec`, which accepts the encoded OOS instances `(A, O, K)` with `OOSAccepts A O K` (pairwise
distinct points of `A`, positively weighted points of `O` on scaffolds of `A`, and a
non-conflicting realization of `A` reaching the objective `K`), is NP-hard.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Theorem 8. -/
theorem oosDec_npHard : Cslib.Complexity.NPHard oosDec := by
  apply Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.Karp.indSetDec_npHard
  refine ⟨reduceCircOOS, isPolyTime_reduceCircOOS, fun x => ?_⟩
  rw [indSetDec_eq_oosCircularDec_reduceCircOOS]
  have hnil : oosCircularDec [] = oosDec [] := by
    simp [oosCircularDec_nil, oosDec, oosDecWith, bitDecode_nil]
  unfold reduceCircOOS
  split
  · next k n bits _ =>
    split
    · apply Bool.eq_iff_iff.2
      simp only [oosCircularDec, oosDec, oosDecWith, bitDecode_bitEncode, decodeInstance_oosOf,
        decide_eq_true_eq, true_and]
      exact and_iff_right ⟨n, rfl⟩
    · exact hnil
  · exact hnil

end WantedExt.Biology.ComputationalBiology.OrderedScaffoldOrientationWanted
