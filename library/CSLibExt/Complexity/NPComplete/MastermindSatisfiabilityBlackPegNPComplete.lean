/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPegDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg
import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPegMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# BLACK-PEG MASTERMIND SATISFIABILITY is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg

/-- **BLACK-PEG MASTERMIND SATISFIABILITY is NP-complete.** The decision problem on bitstrings, with
the number of colors and the length of the code included in the input, belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. T. Goodrich, "On the algorithmic complexity of the Mastermind game with black-peg
results", Information Processing Letters 109(13) (2009), 675-678, doi:10.1016/j.ipl.2009.02.021,
arXiv:0904.4911 (Section 2, Theorem 1). -/
public theorem mastermindSatisfiabilityBlackPeg_npComplete :
    Cslib.Complexity.NPComplete mastermindSatisfiabilityBlackPegDec :=
  Cslib.Complexity.NPComplete.mk mastermindSatisfiabilityBlackPeg_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_mastermindSatisfiabilityBlackPeg)

end MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg
