/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.NullLimit

/-! # Limit of a sequence with a one-sided omission -/

namespace MathlibExt.Dynamics.IndefiniteValues

example {g : M3} (hg : g.det ≠ 0) (hi : IndependentImage (gram g))
    (ho : Omits 1 (gram g)) : ∃ f, gram f 0 0 = 0 ∧ Omits 1 (gram f) ∧ f.det ≠ 0 := by
  obtain ⟨f, hd, he, h⟩ := null_limit hg hi one_ne_zero ho
  exact ⟨f, by rw [gram_first, he, standard_value]; simp, h.omits, hd⟩

end MathlibExt.Dynamics.IndefiniteValues
