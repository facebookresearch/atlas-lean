/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Arcs

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : Arc (3, -1) (-2, -1) 2 2 0 {p | -2 < p.1 ∧ p.1 < 3} := by
  apply (Goes.arc (i := 2) (x := (3, -1)) (y := (-2, -1)) (by simp [Goes])).mono
  exact fun _ h => ⟨h.2.1, h.1.1⟩

example : Arc (0, 0) (0, 1) 1 1 0 ∅ := by
  exact ⟨[], rfl, rfl, .nil, by simp⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
