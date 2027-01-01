/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTreeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTreeMemNP
import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTreeHardness

/-!
# FIREFIGHTER on trees of maximum degree at most three is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree

/-- **FIREFIGHTER on trees of maximum degree at most three is NP-complete.** The root is the
initial fire location, and the input includes a positive bound on the number of vertices that
burn. The bitstring decision problem belongs to NP, and every decision problem in NP reduces to
it by a polynomial-time many-one reduction.

Source: S. Finbow, A. King, G. MacGillivray and R. Rizzi, "The firefighter problem for graphs of
maximum degree three", Discrete Mathematics 307 (2007), 2094-2105,
doi:10.1016/j.disc.2005.12.053. -/
public theorem firefighterMaxDegreeThreeTree_npComplete :
    Cslib.Complexity.NPComplete firefighterMaxDegreeThreeTreeDec :=
  Cslib.Complexity.NPComplete.mk firefighterMaxDegreeThreeTree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_firefighterMaxDegreeThreeTree)

end MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree
