/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BeardwoodHaltonHammersley

/-!
# Tests for closed tour lengths
-/

namespace MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted

example {Ω : Type*} (points : ℕ → Ω → PlanarPoint) (ω : Ω) :
    normalizedTourLength points ω 0 = 0 := by
  simp [normalizedTourLength]

example {n : ℕ} (p : PlanarPoint) : shortestTourLength (fun _ : Fin n => p) = 0 := by
  classical
  obtain ⟨σ, _, he⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    (f := tourLength (fun _ : Fin n => p)) ⟨Equiv.refl _, Finset.mem_univ _⟩
  rw [shortestTourLength, he]
  simp [tourLength]

end MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted
