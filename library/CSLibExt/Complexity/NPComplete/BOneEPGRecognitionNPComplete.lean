/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BOneEPGRecognitionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.BOneEPGRecognitionHardness
import CSLibExt.Complexity.NPComplete.BOneEPGRecognitionBOneEPGRecognitionMemNP

/-!
# B1-EPG RECOGNITION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BOneEPGRecognition

/-- **B1-EPG RECOGNITION is NP-complete.**

Source: D. Heldt, K. Knauer and T. Ueckerdt, "Edge-intersection graphs of grid paths: the
bend-number", Discrete Applied Mathematics 167 (2014), 144-162, doi:10.1016/j.dam.2013.10.035,
Section 7 (arXiv:1009.2861). -/
public theorem bOneEPGRecognition_npComplete :
    Cslib.Complexity.NPComplete bOneEPGRecognitionDec :=
  Cslib.Complexity.NPComplete.mk bOneEPGRecognition_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_bOneEPGRecognition)

end MetaMathlibExt.Complexity.NPComplete.BOneEPGRecognition
