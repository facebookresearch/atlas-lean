/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.Numerical3DMDefs
import CSLibExt.Complexity.NPComplete.Numerical3DMHardness
import CSLibExt.Complexity.NPComplete.Numerical3DMMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NUMERICAL 3-DIMENSIONAL MATCHING is NP-complete

This module proves `numerical3DM_npComplete`: NUMERICAL 3-DIMENSIONAL MATCHING is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Numerical3DM

/-- **NUMERICAL 3-DIMENSIONAL MATCHING is NP-complete.** The decision problem NUMERICAL
3-DIMENSIONAL MATCHING belongs to NP, and every decision problem $L$ in NP has a polynomial-time
many-one reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/number-and-packing-problems/`
`partition-subset-sum-and-knapsack-problems/numerical-3-dimensional-matching/`
`numerical3-dm-np-complete.md`,
which credits [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory
of NP-Completeness* (problem NUMERICAL 3-DIMENSIONAL MATCHING, strongly
NP-complete)][garey1979computers] (not read; unverified). -/
public theorem numerical3DM_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete numerical3DMDec :=
  ⟨numerical3DM_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_numerical3DM⟩

end MetaMathlibExt.Complexity.NPComplete.Numerical3DM
