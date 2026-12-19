/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLatenessHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLateness

/-- The reduction theorem has the expected `PolyManyOneRed` type from SAT to
`F3;R1|p_ij=1;t_ik;r_i|L_max`. -/
example :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopThreeMachinesUnitReleaseLatenessDec :=
  satDec_polyManyOneRed_robotFlowShopThreeMachinesUnitReleaseLateness

/-- Combining the reduction with Cook-Levin hardness of SAT yields NP-hardness of
`F3;R1|p_ij=1;t_ik;r_i|L_max`. -/
example : Cslib.Complexity.NPHard robotFlowShopThreeMachinesUnitReleaseLatenessDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_robotFlowShopThreeMachinesUnitReleaseLateness

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLateness
