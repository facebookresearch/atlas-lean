/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Complete

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : rectilinearPlanarityDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
    ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ MetaMathlibExt.ComplexityTheory.NP →
        Cslib.CookLevin.PolyManyOneRed L rectilinearPlanarityDec :=
  rectilinearPlanarity_npComplete

example : Cslib.CookLevin.PolyManyOneRed MonotoneThreeSat.monotoneThreeSatDec
    rectilinearPlanarityDec :=
  rectilinearPlanarity_npComplete.2 _ MonotoneThreeSat.monotoneThreeSat_npComplete.1

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
