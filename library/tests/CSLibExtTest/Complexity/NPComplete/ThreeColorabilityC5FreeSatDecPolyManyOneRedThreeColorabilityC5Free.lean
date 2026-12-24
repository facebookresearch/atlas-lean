/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  CSLibExt.Complexity.NPComplete.ThreeColorabilityC5FreeSatDecPolyManyOneRedThreeColorabilityC5Free
import CSLibExt.Computability.Complexity.Karp.ColorComplete

/-!
# Consequences of the SAT reduction to C5-free three-colorability

The reduction transfers the universal NP-hardness of SAT to C5-free three-colorability.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace ThreeColorabilityC5FreeSatDecPolyManyOneRedThreeColorabilityC5Free

open MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC5Free

example : Cslib.Complexity.NPHard threeColorabilityC5FreeDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_threeColorabilityC5Free

end ThreeColorabilityC5FreeSatDecPolyManyOneRedThreeColorabilityC5Free
end CSLibExtTest.Complexity.NPComplete
