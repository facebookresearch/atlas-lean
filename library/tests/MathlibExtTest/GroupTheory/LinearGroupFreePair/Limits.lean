/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Limits

/-!
# Comparing both ranks after compression
-/

open MathlibExt.GroupTheory.LinearGroupFreePair

example {G K : Type} [Group G] [NormedField K] {n : ℕ} {ρ : G →* Mat n K}
    {A B : Mat n K} (h : AnnihilatingPair ρ A B)
    (hr : ∀ X Y, AnnihilatingPair ρ X Y → A.rank ≤ X.rank)
    (g : G) (hf : A * ρ g * B ≠ 0) (hb : A * ρ g⁻¹ * B ≠ 0) :
    JointLimit ρ (A * ρ g * B) (A * ρ g⁻¹ * B) ∧
      (A * ρ g * B).rank = (A * ρ g⁻¹ * B).rank := by
  obtain ⟨hp, hc, hd⟩ := h.compress hr g hf hb
  exact ⟨hp.joint, hc.trans hd.symm⟩
