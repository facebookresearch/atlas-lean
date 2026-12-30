/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanarHardness
import CSLibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanarMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # Tests for the SAT reduction to INDEPENDENT SET on 2-connected cubic planar graphs -/

open MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanar

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    independentSetTwoConnectedCubicPlanarDec :=
  satDec_polyManyOneRed_independentSetTwoConnectedCubicPlanar

-- With the membership half, the problem is NP-complete.
example : Cslib.Complexity.NPComplete independentSetTwoConnectedCubicPlanarDec :=
  Cslib.Complexity.NPComplete.mk independentSetTwoConnectedCubicPlanar_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      (fun _ hA => Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 _ hA)
      satDec_polyManyOneRed_independentSetTwoConnectedCubicPlanar)
