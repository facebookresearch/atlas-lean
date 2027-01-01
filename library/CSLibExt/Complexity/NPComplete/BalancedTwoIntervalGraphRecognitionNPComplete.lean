/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognitionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognitionHardness
import CSLibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognitionMemNP

/-!
# BALANCED 2-INTERVAL GRAPH RECOGNITION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognition

/-- **BALANCED 2-INTERVAL GRAPH RECOGNITION is NP-complete.**

Source: P. Gambette and S. Vialette, "On restrictions of balanced 2-interval graphs",
Graph-Theoretic Concepts in Computer Science (WG 2007), Lecture Notes in Computer Science 4769
(2007), 55-65, doi:10.1007/978-3-540-74839-7_6 (arXiv:0704.1571; Section 1; Theorem 1). ISGCI,
class "balanced 2-interval" (gc_876), problem Recognition. -/
public theorem balancedTwoIntervalGraphRecognition_npComplete :
    Cslib.Complexity.NPComplete balancedTwoIntervalGraphRecognitionDec :=
  Cslib.Complexity.NPComplete.mk balancedTwoIntervalGraphRecognition_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_balancedTwoIntervalGraphRecognition)

end MetaMathlibExt.Complexity.NPComplete.BalancedTwoIntervalGraphRecognition
