/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Hairpin

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (F : Axes) (e : Link) :
    ∃ p, Patch e 2 (F.point 0 (-6)) (F.point 9 (-3)) Set.univ p :=
  F.hairpin e 6 9 3 (by decide) (by decide) le_rfl (by simp) (by simp) (by simp)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
