/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RectangleSides

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (z : ℤ × ℤ) :
    excess z (0, 0) (3, 0) 0 (-1) + (excess z (3, 0) (3, -2) 3 (-1) +
      (excess z (3, -2) (0, -2) 2 (-1) + excess z (0, -2) (0, 0) 1 (-1))) ≤ 1 :=
  right_rectangle z ⟨by decide, rfl⟩ ⟨rfl, by decide⟩ ⟨by decide, rfl⟩ ⟨rfl, by decide⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
