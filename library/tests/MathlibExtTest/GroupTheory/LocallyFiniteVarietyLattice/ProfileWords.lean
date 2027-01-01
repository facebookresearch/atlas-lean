/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.ProfileWords

/-! Test realizability of a fourth power and of a nested bracket. -/

open MathlibExt.GroupTheory.LocallyFiniteVarietyLattice


example (v : Space 1 →ₗ[K] K) :
    ∃ w : Word, ∀ (ρ : Word →* Control 2),
      ρ w = (Profile.cell (fourth (v.comp (substMap 1 ρ))), 1) := by
  obtain ⟨w, hw⟩ := profile_word (.power v)
  exact ⟨w, hw 2⟩

example (f : Space 2 →ₗ[K] Block) :
    ∃ w : Word, ∀ (ρ : Word →* Control 1),
      ρ w = (Profile.cell (pull nested (f.comp (substMap 2 ρ))), 1) := by
  obtain ⟨w, hw⟩ := profile_word (.nest f)
  exact ⟨w, hw 1⟩
