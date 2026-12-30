/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutClawFreeDefs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutClawFreeHardness
import CSLibExt.Complexity.NPComplete.SimpleMaxCutClawFreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM CUT ON CLAW-FREE GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutClawFree

/-- **MAXIMUM CUT ON CLAW-FREE GRAPHS is NP-complete.** The following problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction: given a
claw-free graph and a positive integer `K`, can the vertices be split into two sets with at least
`K` edges between them?

Source: H. L. Bodlaender and K. Jansen, "On the complexity of the maximum cut problem", Nordic
Journal of Computing 7(1) (2000), 14-31 (conference version: STACS 94, LNCS 775 (1994), 769-780,
doi:10.1007/3-540-57785-8_189). C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva,
"Revising Johnson's table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200,
doi:10.1016/j.dam.2021.05.021, Table 1 (MAX CUT on CLAW-FREE: N [20], [20] = Bodlaender and Jansen).
-/
public theorem simpleMaxCutClawFree_npComplete :
    Cslib.Complexity.NPComplete simpleMaxCutClawFreeDec :=
  Cslib.Complexity.NPComplete.mk simpleMaxCutClawFree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_simpleMaxCutClawFree)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutClawFree
