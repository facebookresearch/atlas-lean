/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BOneCPGRecognitionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.BOneCPGRecognitionHardness
import CSLibExt.Complexity.NPComplete.BOneCPGRecognitionBOneCPGRecognitionMemNP

/-!
# B1-CPG RECOGNITION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition

/-- **B1-CPG RECOGNITION is NP-complete.**

Source: N. Champseix, E. Galby, A. Munaro and B. Ries, "CPG graphs: Some structural and hardness
results", Discrete Applied Mathematics 290 (2021), 17-35, doi:10.1016/j.dam.2020.11.018
(arXiv:1903.01805; Section 1; Theorem 9). ISGCI
(https://www.graphclasses.org/classes/gc_1338.html), class B_1-CPG, problem "Recognition". -/
public theorem bOneCPGRecognition_npComplete :
    Cslib.Complexity.NPComplete bOneCPGRecognitionDec :=
  Cslib.Complexity.NPComplete.mk bOneCPGRecognition_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_bOneCPGRecognition)

end MetaMathlibExt.Complexity.NPComplete.BOneCPGRecognition
