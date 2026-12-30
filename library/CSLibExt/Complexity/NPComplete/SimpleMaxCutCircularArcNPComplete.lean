/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcDefs
import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcHardness
import CSLibExt.Complexity.NPComplete.SimpleMaxCutCircularArcSimpleMaxCutCircularArcMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM CUT ON CIRCULAR-ARC GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc

/-- **MAXIMUM CUT ON CIRCULAR-ARC GRAPHS is NP-complete.** The following problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction: given a
circular-arc graph and a positive integer `K`, can the vertices be split into two sets with at least
`K` edges between them?

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6
(1985), 434-451, doi:10.1016/0196-6774(85)90012-4, Table 1 (SIMPLE MAX CUT for circular-arc graphs,
open there). C. M. H. de Figueiredo, A. A. de Melo, D. Sasaki and A. Silva, "Revising Johnson's
table for the 21st century", Discrete Applied Mathematics 323 (2022), 184-200,
doi:10.1016/j.dam.2021.05.021, Table 1 (entry N [1]). R. Adhikary, K. Bose, S. Mukherjee and B. Roy,
"Complexity of maximum cut on interval graphs", Discrete & Computational Geometry 70 (2023),
307-322, doi:10.1007/s00454-022-00472-y, Theorem 1. R. M. McConnell, "Linear-time recognition of
circular-arc graphs", Algorithmica 37 (2003), 93-147, doi:10.1007/s00453-003-1032-7. K. S. Booth and
G. S. Lueker, "Testing for the consecutive ones property, interval graphs, and graph planarity using
PQ-tree algorithms", Journal of Computer and System Sciences 13 (1976), 335-379,
doi:10.1016/S0022-0000(76)80045-1. -/
public theorem simpleMaxCutCircularArc_npComplete :
    Cslib.Complexity.NPComplete simpleMaxCutCircularArcDec :=
  Cslib.Complexity.NPComplete.mk simpleMaxCutCircularArc_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_simpleMaxCutCircularArc)

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCircularArc
