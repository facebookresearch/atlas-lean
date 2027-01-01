/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Cones
import Mathlib.Tactic

/-!
# Signed transitions and a fixed error tolerance
-/

open MathlibExt.GroupTheory.LinearGroupFreePair

variable {G E K : Type} [Group G] [NormedAddCommGroup E] [NormedField K] [NormedSpace K E]

example (g : Fin 2 → G) : signed g (opposite (0, true)) = (g 0)⁻¹ := rfl

example (g : Fin 2 → G) (ρ : G →* Module.End K E)
    (L : Letter → Module.End K E) (hn : ∀ i, L i ≠ 0)
    (hb : ∀ i x, ‖L i x‖ ≤ ‖x‖) (hz : ∀ i x, L (opposite i) (L i x) = 0)
    (ht : ∀ i j, j ≠ opposite i → ∀ x, ‖L i x‖ ≤ ‖L j (L i x)‖)
    (he : ∀ i, ∃ a : K, a ≠ 0 ∧
      ∀ x, ‖a • ρ (signed g i) x - L i x‖ ≤ ‖x‖ / 16) :
    Function.Injective (FreeGroup.lift g) := by
  refine free_of_cones g ρ L (c := 1 / 2) (M := 1) (by norm_num) (by norm_num)
    le_rfl hn (by simpa only [one_mul] using hb) hz ?_ ?_
  · rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    simpa only [one_mul] using ht
  intro i
  obtain ⟨a, ha, he⟩ := he i
  exact ⟨a, ha, fun x ↦ by linarith [he x]⟩
