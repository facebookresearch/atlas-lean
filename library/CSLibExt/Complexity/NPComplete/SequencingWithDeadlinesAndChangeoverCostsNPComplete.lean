/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCostsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts
import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCostsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Sequencing with deadlines and changeover costs is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts

/-- The decision problem of meeting all deadlines on one processor within a given budget for
compiler changes belongs to NP. Every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS6] SEQUENCING WITH DEADLINES AND SET-UP
TIMES, p. 238.
J. Bruno and P. Downey, "Complexity of task sequencing with deadlines, set-up times and
changeover costs", SIAM Journal on Computing 7 (1978), 393-404, doi:10.1137/0207031. -/
public theorem sequencingWithDeadlinesAndChangeoverCosts_npComplete :
    Cslib.Complexity.NPComplete sequencingWithDeadlinesAndChangeoverCostsDec :=
  Cslib.Complexity.NPComplete.mk sequencingWithDeadlinesAndChangeoverCosts_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_sequencingWithDeadlinesAndChangeoverCosts)

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts
