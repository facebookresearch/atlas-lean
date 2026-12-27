/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Drawing

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

example {V : Finset ℕ} {F : Multiset (List Step)} (h : Disk V F) :
    ∃ p : Placement, Set.InjOn p V ∧ ∀ e ∈ sides F, Fits p e := by
  obtain ⟨p, hp⟩ := h.draw
  exact ⟨p, hp.injective, fun e he => hp.fits e (Multiset.mem_toFinset.mp he)⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
