/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.RationalShear

/-! # A single nonzero integral shear -/

namespace MathlibExt.Dynamics.IndefiniteValues

example {f : M3} (hd : f.det ≠ 0) (hf : f.col 0 = ![1, 0, 0]) (ha : Approached 1 f) :
    ∃ g γ : M3, g.det ≠ 0 ∧ Change γ ∧ ∃ t : ℝ, t ≠ 0 ∧ shear t * g = g * γ := by
  obtain ⟨g, hg, -, -, u, hu, h⟩ := discrete_shear one_ne_zero hd hf ha
  obtain ⟨γ, hγ, he⟩ := h 1
  exact ⟨g, γ, hg, hγ, u, hu, by simpa using he⟩

end MathlibExt.Dynamics.IndefiniteValues
