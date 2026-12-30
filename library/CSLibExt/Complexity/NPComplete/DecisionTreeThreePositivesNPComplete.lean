/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DecisionTreeThreePositivesDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DecisionTreeThreePositivesHardness
import CSLibExt.Complexity.NPComplete.DecisionTreeThreePositivesMemNP

/-!
# DECISION TREE (tests with at most three positives) is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives

/-- DECISION TREE is NP-complete when each test is positive on at most three objects.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [MS15] DECISION TREE. L. Hyafil and R. L.
Rivest, "Constructing optimal binary decision trees is NP-complete", Information Processing
Letters 5 (1976), 15-17, doi:10.1016/0020-0190(76)90095-8. -/
public theorem decisionTreeThreePositives_npComplete :
    Cslib.Complexity.NPComplete decisionTreeThreePositivesDec :=
  Cslib.Complexity.NPComplete.mk decisionTreeThreePositives_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_decisionTreeThreePositives)

end MetaMathlibExt.Complexity.NPComplete.DecisionTreeThreePositives
