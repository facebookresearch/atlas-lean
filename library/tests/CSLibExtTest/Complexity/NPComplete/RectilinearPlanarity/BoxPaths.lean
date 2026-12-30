/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.BoxPaths

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {p : Plot Label} {e : Link} (h : Drawn p e 2) :
    ∃ i j t, p.Path (baseLabel e.1) (baseLabel (tip e)) i j t {z | LinkMark e z} ∧
      (t = 2 ∨ t = -2) := by
  obtain ⟨i, j, t, ht, ha⟩ := h.path (by decide)
  exact ⟨i, j, t, ht, by omega⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
