/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Frame

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

private def axes : Axes := ⟨(3, -1), 2, 3, by decide, by decide⟩

example : axes.read (2, -3) = (1, 2) := axes.read_point 1 2

example : Goes (2, -3) (2, -5) 3 := axes.up (b := 2) (d := 4) (by decide) 1

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
