/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DeadlineWeightedCompletionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DeadlineWeightedCompletionHardness
import CSLibExt.Complexity.NPComplete.DeadlineWeightedCompletionDeadlineWeightedCompletionMemNP

/-!
# SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH DEADLINES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DeadlineWeightedCompletion

/-- **SEQUENCING TO MINIMIZE WEIGHTED COMPLETION TIME WITH DEADLINES is NP-complete.** The decision
problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS4] SEQUENCING TO MINIMIZE WEIGHTED COMPLETION
TIME, p. 237, comment; J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine
scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362,
doi:10.1016/S0167-5060(08)70743-X, Theorem 4(b) (`n|1|L_max ≤ 0|Σw_jC_j`). -/
public theorem deadlineWeightedCompletion_npComplete :
    Cslib.Complexity.NPComplete deadlineWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk deadlineWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_deadlineWeightedCompletion)

end MetaMathlibExt.Complexity.NPComplete.DeadlineWeightedCompletion
