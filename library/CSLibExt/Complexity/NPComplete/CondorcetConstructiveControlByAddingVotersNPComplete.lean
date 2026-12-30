/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVotersDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVotersMemNP
import CSLibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVotersSatDecPolyManyOneRedCondorcetConstructiveControlByAddingVoters

/-!
# CONDORCET CONSTRUCTIVE CONTROL BY ADDING VOTERS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVoters

/-- CONDORCET CONSTRUCTIVE CONTROL BY ADDING VOTERS is NP-complete.

Source: J. J. Bartholdi III, C. A. Tovey, and M. A. Trick, "How hard is it to control an
election?", Mathematical and Computer Modelling 16 (1992), 27-40,
doi:10.1016/0895-7177(92)90085-Y. E. Hemaspaandra, L. A. Hemaspaandra, and J. Rothe, "Anyone but
him: The complexity of precluding an alternative", Proceedings of the 20th National Conference
on Artificial Intelligence (AAAI 2005), 95-101 (Table 1). -/
public theorem condorcetConstructiveControlByAddingVoters_npComplete :
    Cslib.Complexity.NPComplete condorcetConstructiveControlByAddingVotersDec :=
  Cslib.Complexity.NPComplete.mk condorcetConstructiveControlByAddingVoters_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_condorcetConstructiveControlByAddingVoters)

end MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVoters
