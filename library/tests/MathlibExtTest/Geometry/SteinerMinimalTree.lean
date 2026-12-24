/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinerMinimalTree

/-! # Tests for Steiner minimal trees -/

namespace MathlibExtTest.Geometry.SteinerMinimalTree

open MathlibExt.Geometry.SteinerRatio
open WantedExt.Geometry.SteinerMinimalTreeWanted

example (M : Finset Plane) (hM : M.Nonempty) (W : Finset Plane) (G : SimpleGraph W)
    (hMissing : ¬ M ⊆ W) : ¬ (isSteinerMinimalTree M hM W G).1 :=
  fun h => hMissing ((isSteinerMinimalTree M hM W G).2.mp h).1

end MathlibExtTest.Geometry.SteinerMinimalTree
