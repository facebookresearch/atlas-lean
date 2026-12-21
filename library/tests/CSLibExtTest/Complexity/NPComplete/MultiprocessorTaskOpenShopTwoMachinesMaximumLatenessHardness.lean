/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLatenessHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLateness

/-- The proved reduction has the expected `PolyManyOneRed` type from SAT to `OMPT2||L_max`. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec :=
  satDec_polyManyOneRed_multiprocessorTaskOpenShopTwoMachinesMaximumLateness

/-- Combining the reduction with Cook-Levin yields NP-hardness of `OMPT2||L_max`. -/
example : Cslib.Complexity.NPHard multiprocessorTaskOpenShopTwoMachinesMaximumLatenessDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_multiprocessorTaskOpenShopTwoMachinesMaximumLateness

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesMaximumLateness
