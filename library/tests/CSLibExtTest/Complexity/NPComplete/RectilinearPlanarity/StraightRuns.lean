/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.StraightRuns

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (z : ℤ × ℤ) :
    excess z (6, 1) (3, 1) 2 (-1) + excess z (3, 1) (0, 1) 2 0 =
      excess z (6, 1) (0, 1) 2 (-1) :=
  excess_join _ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
