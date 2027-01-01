/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CliqueThreeIntervalDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CliqueThreeIntervalHardness
import CSLibExt.Complexity.NPComplete.CliqueThreeIntervalMemNP

/-!
# CLIQUE on 3-interval graphs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueThreeInterval

/-- **CLIQUE on 3-interval graphs is NP-complete.** The decision problem on bitstrings belongs
to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: A. Butman, D. Hermelin, M. Lewenstein and D. Rawitz, "Optimization problems in
multiple-interval graphs", ACM Transactions on Algorithms 6(2) (2010), Article 40,
doi:10.1145/1721837.1721856 (SODA 2007, 268-277). recorded in M. C. Francis, D. Gonçalves and P.
Ochem, "The maximum clique problem in multiple interval graphs", Algorithmica 71 (2015),
812-836, doi:10.1007/s00453-013-9828-6, Section 1. M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT19]
CLIQUE. -/
public theorem cliqueThreeInterval_npComplete :
    Cslib.Complexity.NPComplete cliqueThreeIntervalDec :=
  Cslib.Complexity.NPComplete.mk cliqueThreeInterval_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cliqueThreeInterval)

end MetaMathlibExt.Complexity.NPComplete.CliqueThreeInterval
