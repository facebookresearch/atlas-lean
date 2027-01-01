/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CliqueUnitThreeTrackHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to CLIQUE on unit 3-track interval graphs

The public statement, and the NP-hardness it gives together with the Cook–Levin theorem.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeTrack

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec cliqueUnitThreeTrackDec :=
  satDec_polyManyOneRed_cliqueUnitThreeTrack

-- With the Cook–Levin theorem, the reduction makes the problem NP-hard.
example : Cslib.Complexity.NPHard cliqueUnitThreeTrackDec :=
  .of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_cliqueUnitThreeTrack

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitThreeTrack
