/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HexagonalSlitherLinkHardness
import CSLibExt.Complexity.NPComplete.HexagonalSlitherLinkMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

namespace MetaMathlibExt.Complexity.NPComplete.HexagonalSlitherLink

open Cslib.Complexity

example : NPComplete hexagonalSlitherLinkDec :=
  NPComplete.mk hexagonalSlitherLink_mem_NP
    (NPHard.of_polyManyOneRed SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_hexagonalSlitherLink)

end MetaMathlibExt.Complexity.NPComplete.HexagonalSlitherLink
