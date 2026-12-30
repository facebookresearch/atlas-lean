/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Membership

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open BitstringEncoding

example : rectilinearPlanarityDec ∈ ComplexityTheory.NP := memNP

example (w : List Bool) : verifyBits (bitEncode ((0, [(0,0)]) :
    RectilinearPlanarityInstance), w) = false := by
  simp [verifyBits, verify, WellFormed]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
