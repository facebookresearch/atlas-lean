/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.ThreePartitionDefs
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Complexity.NPComplete.ThreePartitionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 3-PARTITION is NP-complete

`threePartition_npComplete` combines membership in NP with the reduction from SAT.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreePartition

/-- **3-PARTITION is NP-complete.** The decision problem 3-PARTITION on bitstrings is in NP, and
every decision problem $L$ in NP has a polynomial-time many-one reduction to it.

Derived here from `threePartition_mem_NP` and `satDec_polyManyOneRed_threePartition` with the
Cook–Levin theorem.

Source: [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness* (3-PARTITION, strongly NP-complete)][garey1979computers] (not read;
unverified). -/
theorem threePartition_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete threePartitionDec :=
  -- Membership in NP, and NP-hardness carried from SAT (Cook–Levin) along the reduction.
  ⟨threePartition_mem_NP, Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_threePartition⟩

end MetaMathlibExt.Complexity.NPComplete.ThreePartition
