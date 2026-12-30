/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.RectangleUnion

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {V : Finset ℕ} {F : Multiset (List Step)} (h : Disk V F) (hr : Rectangular F) : ∃ p, Grid V (darts F) p := by
  obtain ⟨p, hp⟩ := h.coordinates hr
  exact ⟨p, h.grid hr hp⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
