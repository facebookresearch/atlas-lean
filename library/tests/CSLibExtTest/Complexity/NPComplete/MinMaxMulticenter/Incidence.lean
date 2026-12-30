/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinMaxMulticenter.Incidence

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter

open BitstringEncoding (bitEncode)

-- Even the empty cover on zero vertices gives a positive center budget.
example : coverInstance 0 [] 0 = (2, [(0, 1, 1)], [1, 1], 1, 1, 1) := by
  rw [coverInstance_eq]
  decide

example : minMaxMulticenterDec (bitEncode (coverInstance 0 [] 0)) = true := by
  exact (coverInstance_iff le_rfl (by simp)).mpr ⟨∅, rfl, by simp⟩

-- A single center cannot serve both the leaf and the subdivision vertex,
-- even if it is allowed to lie in the interior of an edge.
example : minMaxMulticenterDec (bitEncode (coverInstance 2 [(0, 1)] 0)) = false := by
  rw [Bool.eq_false_iff, ne_eq, coverInstance_iff (by decide) (by decide)]
  rintro ⟨S, hs, hc⟩
  simp [Finset.card_eq_zero.mp hs] at hc

-- One original vertex hits both edges. The hub also serves the isolated vertex 3.
example : minMaxMulticenterDec (bitEncode (coverInstance 4 [(0, 1), (1, 2)] 1)) = true := by
  apply (coverInstance_iff (by decide) (by decide)).mpr
  exact ⟨{1}, by decide, by decide⟩

end MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenter
