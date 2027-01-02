/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeHardness
import CSLibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# BANDWIDTH for trees of maximum degree 3: hardness tests

The reduction from SAT transfers NP-hardness, and with membership in NP it gives
NP-completeness. The checks below run the front end of the reduction on small padded
3-PARTITION instances: malformed ones (a length that is not a multiple of three, a number above
the target, a target above the padding, a wrong sum) give the no-instance, and the empty
instance gives the yes-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeHardness

open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.BandwidthTreesMaxDegreeThree

-- Transfer hardness for arbitrary NP languages through binary SAT.
example : NPHard bandwidthTreesMaxDegreeThreeDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_bandwidthTreesMaxDegreeThree

-- Membership in NP and hardness.
example : NPComplete bandwidthTreesMaxDegreeThreeDec :=
  NPComplete.mk bandwidthTreesMaxDegreeThree_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_bandwidthTreesMaxDegreeThree)

-- Rejected: two numbers, not a multiple of three.
example : redC ([true, true], ([1, 1], 1)) = noI := by decide

-- Rejected: a number above the target.
example : redC ([true, true, true], ([2, 0, 0], 1)) = noI := by decide

-- Rejected: the target above the padding.
example : redC ([true], ([1, 1, 1], 3)) = noI := by decide

-- Rejected: the numbers do not add up to `m B`.
example : redC ([true, true], ([0, 0, 0], 1)) = noI := by decide

-- Accepted: the empty instance, which has the empty partition.
example : redC ([true], ([], 1)) = yesI := by decide

-- The yes-instance is a yes-instance and the no-instance a no-instance.
example : bandwidthTreesMaxDegreeThreeDec (MetaMathlibExt.BitstringEncoding.bitEncode yesI) =
    true := by
  unfold bandwidthTreesMaxDegreeThreeDec
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  exact yes_ok

example : bandwidthTreesMaxDegreeThreeDec (MetaMathlibExt.BitstringEncoding.bitEncode noI) =
    false := by
  unfold bandwidthTreesMaxDegreeThreeDec
  rw [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  rw [decide_eq_false_iff_not]
  exact fun h => no_not h.1

end CSLibExtTest.Complexity.NPComplete.BandwidthTreesMaxDegreeThreeHardness
