/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR TREE-PRECEDENCE SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime

/-- **TWO-PROCESSOR TREE-PRECEDENCE SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME is
NP-complete.** The decision problem over bitstrings belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS13] SCHEDULING TO MINIMIZE WEIGHTED
COMPLETION TIME, comment.

Source: R. Sethi, "On the complexity of mean flow time scheduling", Mathematics of Operations
Research 2 (1977), 320-330. -/
public theorem twoProcessorTreePrecedenceCompletionTime_npComplete :
    Cslib.Complexity.NPComplete twoProcessorTreePrecedenceCompletionTimeDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorTreePrecedenceCompletionTime_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorTreePrecedenceCompletionTime)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime
