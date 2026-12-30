/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Potential

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {V : Finset ℕ} {F : Multiset (List Step)} (h : Disk V F)
    (p : Dart → ℚ) (hp : ∀ e ∈ sides F, p e.rev = -p e)
    (hz : ∀ f, ∑ e ∈ sides F, rise f e * p e = 0) :
    ∃ g, ∀ e ∈ sides F, jump F g e = p e := by
  obtain ⟨f, g, he⟩ := h.potential p hp
  have hf := h.rise_zero (f := f) (g := g) (by
    refine Eq.trans (Finset.sum_congr rfl fun e hm => ?_) (hz f)
    rw [he _ hm])
  exact ⟨g, fun e hm => by simpa [current, hf _ hm] using he e hm⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
