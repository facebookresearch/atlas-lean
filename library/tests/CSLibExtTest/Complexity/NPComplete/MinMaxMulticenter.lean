/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinMaxMulticenter
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec minMaxMulticenterDec :=
  satDec_polyManyOneRed_minMaxMulticenter

-- Hardness transfers without any NP membership assumption on the target.
example : Cslib.Complexity.NPHard minMaxMulticenterDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_minMaxMulticenter

end MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter
