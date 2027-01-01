/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnorderedTreeEditDistanceDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnorderedTreeEditDistanceHardness
import CSLibExt.Complexity.NPComplete.UnorderedTreeEditDistanceMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # UNORDERED TREE EDIT DISTANCE is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.UnorderedTreeEditDistance

/-- **UNORDERED TREE EDIT DISTANCE is NP-complete.** The decision problem over bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: K. Zhang, R. Statman and D. Shasha, "On the editing distance between unordered labeled
trees", Information Processing Letters 42(3) (1992), 133-139, doi:10.1016/0020-0190(92)90136-J
(NP-complete even for binary trees over a two-letter label alphabet).

Source: R. D. M. Page and G. Valiente, "An edit script for taxonomic classifications", BMC
Bioinformatics 6 (2005), 208, doi:10.1186/1471-2105-6-208 (records the result for the least
number of operations).

Source: R. Sridharamurthy, T. B. Masood, A. Kamakshidasan and V. Natarajan, "Edit distance
between merge trees", IEEE Transactions on Visualization and Computer Graphics 26(3) (2020),
1518-1531, doi:10.1109/TVCG.2018.2873612, arXiv:2207.08511 (Section 2.3 and Section 3.1: the
edit operations, and the edit distance as the cost of a cheapest one-to-one, ancestor-preserving
mapping). -/
public theorem unorderedTreeEditDistance_npComplete :
    Cslib.Complexity.NPComplete unorderedTreeEditDistanceDec :=
  Cslib.Complexity.NPComplete.mk unorderedTreeEditDistance_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unorderedTreeEditDistance)

end MetaMathlibExt.Complexity.NPComplete.UnorderedTreeEditDistance
