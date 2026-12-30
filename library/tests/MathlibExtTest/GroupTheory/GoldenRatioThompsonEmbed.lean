/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GoldenRatioThompsonEmbed

/-! # Tests for the non-embedding of the golden-ratio Thompson group -/

namespace MathlibExtTest.GroupTheory.GoldenRatioThompsonEmbed

open MathlibExt.GroupTheory.GoldenRatioThompsonEmbedWanted

-- The identity map fails to send the golden-ratio group into F.
example : ∃ g ∈ clearyFTau, g ∉ thompsonF := by
  by_contra h
  apply conjecture_refuted
  refine ⟨id, fun g hg => ?_, Function.injective_id.injOn, fun _ _ _ _ => rfl⟩
  by_contra hf
  exact h ⟨g, hg, hf⟩

-- Any permutation homomorphism sending the golden-ratio group into F identifies two members.
example (φ : Equiv.Perm ℝ →* Equiv.Perm ℝ)
    (hφ : ∀ g ∈ clearyFTau, φ g ∈ thompsonF) :
    ∃ g ∈ clearyFTau, ∃ h ∈ clearyFTau, g ≠ h ∧ φ g = φ h := by
  by_contra h
  apply conjecture_refuted
  refine ⟨φ, hφ, ?_, fun g _ h _ => map_mul φ g h⟩
  intro g hg k hk he
  by_contra hne
  exact h ⟨g, hg, k, hk, hne, he⟩

end MathlibExtTest.GroupTheory.GoldenRatioThompsonEmbed
