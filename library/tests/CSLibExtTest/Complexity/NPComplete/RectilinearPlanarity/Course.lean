/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Course

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example (a b c d : ℕ) :
    (⟨a, b, c, d, 3, -2⟩ : Course).chain =
      [⟨a, 3, c⟩, ⟨c, 2, d⟩, ⟨d, 1, b⟩] := by
  simp [Course.chain, Course.walk, Course.last]
  decide

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
