/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrackDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrackCliqueUnitThreeCircularTrackMemNP
import CSLibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrackHardness

/-!
# CLIQUE on unit 3-circular track graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrack

/-- **CLIQUE on unit 3-circular track graphs is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: ISGCI (Information System on Graph Classes and their Inclusions), class "unit 3-circular
track" (gc_1089, https://www.graphclasses.org/classes/gc_1089.html), problem Clique:
NP-complete, citing M. C. Francis, D. Gonçalves and P. Ochem, "The maximum clique problem in
multiple interval graphs", Algorithmica 71(4) (2015), 812-836, doi:10.1007/s00453-013-9828-6
(Section 1: t-circular track graphs and their unit subclass; Theorem 10; conference version in
WG 2012, Lecture Notes in Computer Science 7551, 57-68; arXiv:1201.0043). M. R. Garey and D. S.
Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman
(1979), problem [GT19] CLIQUE. -/
public theorem cliqueUnitThreeCircularTrack_npComplete :
    Cslib.Complexity.NPComplete cliqueUnitThreeCircularTrackDec :=
  Cslib.Complexity.NPComplete.mk cliqueUnitThreeCircularTrack_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cliqueUnitThreeCircularTrack)

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeCircularTrack
