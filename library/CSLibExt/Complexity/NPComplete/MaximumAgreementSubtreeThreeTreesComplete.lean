/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesHardness
import CSLibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # MAXIMUM AGREEMENT SUBTREE for three trees is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees

/-- **MAXIMUM AGREEMENT SUBTREE for three trees is NP-complete.** The decision problem over
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: A. Amir and D. Keselman, "Maximum agreement subtree in a set of evolutionary trees:
metrics and efficient algorithms", SIAM Journal on Computing 26(6) (1997), 1656-1669,
doi:10.1137/S0097539794269461 (the maximum homeomorphic agreement subtree problem is NP-complete
for three trees with unbounded degrees).

Source: C. Semple and M. Steel, *Phylogenetics*, Oxford University Press (2003), Section 3.5
(rooted phylogenetic trees correspond to their cluster systems, the hierarchies). -/
public theorem maximumAgreementSubtreeThreeTrees_npComplete :
    Cslib.Complexity.NPComplete maximumAgreementSubtreeThreeTreesDec :=
  Cslib.Complexity.NPComplete.mk maximumAgreementSubtreeThreeTrees_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maximumAgreementSubtreeThreeTrees)

end MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees
