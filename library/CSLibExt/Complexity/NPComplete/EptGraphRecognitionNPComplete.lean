/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EptGraphRecognitionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.EptGraphRecognitionHardness
import CSLibExt.Complexity.NPComplete.EptGraphRecognitionMemNP

/-!
# EPT GRAPH RECOGNITION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.EptGraphRecognition

/-- **EPT GRAPH RECOGNITION is NP-complete.**

Source: M. C. Golumbic and R. E. Jamison, "Edge and vertex intersection of paths in a tree",
Discrete Mathematics 55 (1985), 151-159, doi:10.1016/0012-365X(85)90043-3. A. Boyacı, T. Ekim, M.
Shalom and S. Zaks, "Graphs of edge-intersecting non-splitting paths in a tree: representations of
holes, Part I", arXiv:1309.2898, Section 1.2. L. Alcón, M. Gutierrez and M. P. Mazzoleni, "Helly
EPT graphs on bounded degree trees: forbidden induced subgraphs and efficient recognition",
arXiv:1604.08775, Section 2. -/
public theorem eptGraphRecognition_npComplete :
    Cslib.Complexity.NPComplete eptGraphRecognitionDec :=
  Cslib.Complexity.NPComplete.mk eptGraphRecognition_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_eptGraphRecognition)

end MetaMathlibExt.Complexity.NPComplete.EptGraphRecognition
