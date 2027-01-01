/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Basic

/-!
# NP-hardness of total tardiness in the three-machine unit flow shop with chains

Compose the reduction with Cook–Levin for an arbitrary language in NP.
-/

namespace CSLibExtTest.Complexity.NPComplete.F3UnitChainsTotalTardiness

open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness

example : Cslib.Complexity.NPHard f3UnitChainsTotalTardinessDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_f3UnitChainsTotalTardiness

end CSLibExtTest.Complexity.NPComplete.F3UnitChainsTotalTardiness
