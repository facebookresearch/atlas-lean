/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.SquareTurns

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {q : Link → ℤ} (g : Tracks ⟨4, 4, by decide, by decide⟩ q) :
    g.sense 2 2 = g.sense 1 1 ∧ curl q 2 2 ≠ 4 := by
  refine ⟨g.orientation (by decide) (by decide) (by decide) (by decide), ?_⟩
  obtain ⟨ho, _, _, ht⟩ := g.turns (x := 2) (y := 2) (by decide) (by decide)
    (by decide) (by decide)
  omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
