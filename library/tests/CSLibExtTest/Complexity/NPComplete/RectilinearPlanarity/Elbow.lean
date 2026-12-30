/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Elbow

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (F : Axes) (e : Link) :
    ∃ p, Patch e 1 (F.point 0 (-3)) (F.point 3 0) Set.univ p :=
  F.elbow e 3 3 le_rfl le_rfl (by simp) (by simp) (by simp)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
