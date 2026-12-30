/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CliqueUnitTwoIntervalDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CliqueUnitTwoIntervalHardness
import CSLibExt.Complexity.NPComplete.CliqueUnitTwoIntervalMemNP

/-!
# CLIQUE on unit 2-interval graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitTwoInterval

/-- **CLIQUE on unit 2-interval graphs is NP-complete.** The decision problem on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. C. Francis, D. Gonçalves and P. Ochem, "The maximum clique problem in multiple
interval graphs", Algorithmica 71 (2015), 812-836, doi:10.1007/s00453-013-9828-6, Section 5
(Theorem 10 of arXiv:1201.0043v2). M. R. Garey and D. S. Johnson, *Computers and Intractability:
A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT19] CLIQUE. -/
public theorem cliqueUnitTwoInterval_npComplete :
    Cslib.Complexity.NPComplete cliqueUnitTwoIntervalDec :=
  Cslib.Complexity.NPComplete.mk cliqueUnitTwoInterval_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cliqueUnitTwoInterval)

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitTwoInterval
