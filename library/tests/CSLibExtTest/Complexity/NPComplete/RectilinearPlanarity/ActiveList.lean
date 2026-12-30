/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.ActiveList

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example : Listed [(7,8),(4,5)] 4 5 := by simp [Listed]

example {p : ℕ → ℕ × ℕ} (h : Chart (Listed [(7,8)]) p) :
    ∃ q : ℕ → ℕ × ℕ, Chart (Listed [(7,8)]) q ∧ (q 7).1 < 4 := by
  obtain ⟨q,hq,hb⟩ := h.rank
  exact ⟨q, hq, (hb (a := 7) (b := 8) (by simp [Listed])).1⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
