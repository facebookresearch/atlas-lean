/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FirstCohomologyDimensionKourovka16Problem55

namespace MathlibExtTest.GroupTheory.FirstCohomologyDimensionKourovka16Problem55

open MathlibExt.GroupTheory.FirstCohomologyDimensionKourovka16Problem55Wanted

-- A uniform upper bound for these representations must be at least three.
example (d : ℕ)
    (bound : ∀ (k : Type) [Field k] (G : Type) [Group G] [Finite G]
      (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), Function.Injective ρ → IsAbsolutelyIrreducible ρ →
        Module.finrank k (groupCohomology.H1 (Rep.of ρ)) ≤ d) : 3 ≤ d := by
  by_contra! hd
  apply firstCohomologyDimAtMostTwo_refuted
  intro k _ G _ _ V _ _ _ ρ hf hi
  exact (bound k G V ρ hf hi).trans (by omega)

end MathlibExtTest.GroupTheory.FirstCohomologyDimensionKourovka16Problem55
