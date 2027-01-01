/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EvenLengthPathDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.EvenLengthPathHardness
import CSLibExt.Complexity.NPComplete.EvenLengthPathMemNP

/-!
# EVEN LENGTH PATH (directed) is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.EvenLengthPath

/-- **EVEN LENGTH PATH (directed) is NP-complete.**

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 3
(1982), 381-395, doi:10.1016/0196-6774(82)90032-3 (problem [3] EVEN LENGTH PATH). A. S. LaPaugh
and C. H. Papadimitriou, "The even-path problem for graphs and digraphs", Networks 14 (1984),
507-513, doi:10.1002/net.3230140403. -/
public theorem evenLengthPath_npComplete :
    Cslib.Complexity.NPComplete evenLengthPathDec :=
  Cslib.Complexity.NPComplete.mk evenLengthPath_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_evenLengthPath)

end MetaMathlibExt.Complexity.NPComplete.EvenLengthPath
