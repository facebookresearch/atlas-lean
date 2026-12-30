/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RawChecks

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : verify ((0, []), []) = true := by simp [verify, WellFormed, Check]

example (w : List Sites) : verify ((2, [(0,1),(1,0)]), w) = false := by
  simp [verify, WellFormed]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
