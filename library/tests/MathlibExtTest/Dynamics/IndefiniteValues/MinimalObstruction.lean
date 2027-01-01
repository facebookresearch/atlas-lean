/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.MinimalObstruction

/-! # A dense-value criterion from a minimal family -/

namespace MathlibExt.Dynamics.IndefiniteValues

example {A : M3} (hs : A.IsSymm) (hi : IndependentImage A)
    {Y : Set M3} (hm : MinimalFamily Flow Y) (hr : Represented Y)
    (hY : ∀ y ∈ Y, gram y ∈ hull A) (hd : ∀ y ∈ Y, y.det ≠ 0) (hn : ∀ y ∈ Y, NoNull y) :
    Dense (Set.range fun z : Z3 => quadForm A (realCol z)) := by
  by_contra h
  obtain ⟨τ, hτ, ho⟩ := omits_of_not_dense h
  exact no_minimal_family hs hi hτ ho hm hr hY hd hn

end MathlibExt.Dynamics.IndefiniteValues
