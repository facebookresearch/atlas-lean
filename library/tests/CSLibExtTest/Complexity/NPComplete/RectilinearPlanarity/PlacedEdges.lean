/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.PlacedEdges

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : ¬ Check [(3,4)] [] := by simp [Check]

example : ¬ Intersections ((1,2), (0,1), (2,1)) ((3,4), (1,0), (1,2)) := by
  simp [Intersections, Prod.le_def, Prod.ext_iff]

example : Check [] [] := by simp [Check]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
