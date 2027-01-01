/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LongCTwoNotBiholomorphicAMR119Problem0014

/-!
# A long ℂ² distinct from each stage

A counterexample has a proper open copy of ℂ² to which the whole manifold cannot be
biholomorphic.
-/

namespace MathlibExtTest.Analysis.LongCTwoNotBiholomorphicAMR119Problem0014

open MathlibExt.Analysis.LongCTwoNotBiholomorphicAMR119Problem0014Wanted
open scoped Manifold ContDiff

local notation "V" => EuclideanSpace ℂ (Fin 2)
local notation "J" => 𝓘(ℂ, V)

example : ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace V X)
    (_ : IsManifold J ∞ X), IsLongCTwo X ∧
      ∃ U : TopologicalSpace.Opens X, U ≠ ⊤ ∧ Nonempty (U ≃ₘ^∞⟮J, J⟯ V) ∧
        IsEmpty (X ≃ₘ^∞⟮J, J⟯ U) := by
  by_contra h
  apply everyLongCTwoBiholomorphic_refuted
  intro X t c m hX
  obtain ⟨U, hmono, hcov, hu⟩ := hX
  obtain ⟨hne, ⟨e⟩⟩ := hu 0
  by_contra hn
  exact h ⟨X, t, c, m, ⟨U, hmono, hcov, hu⟩, U 0, hne, ⟨e⟩,
    ⟨fun d => hn ⟨d.trans e⟩⟩⟩

end MathlibExtTest.Analysis.LongCTwoNotBiholomorphicAMR119Problem0014
