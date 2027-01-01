/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.ActionImage

/-! # Distinct turns survive passage to the image of the action -/

open MathlibExt.GroupTheory.AmalgamSQ.CosetTree

variable {G : Fin 2 → Type} [∀ i, Group (G i)] {C : Type} [Group C] {φ : ∀ i, C →* G i}

example (hφ : ∀ i, Function.Injective (φ i)) (hp : (φ 0).range ≠ ⊤)
    (hi : (φ 0).range.index = 0) :
    ∃ a b, factorMap φ 0 a • origin φ ≠ factorMap φ 0 b • origin φ ∧
      factorMap φ 0 a⁻¹ • origin φ ≠ factorMap φ 0 b⁻¹ • origin φ := by
  obtain ⟨a, b, _, _, h, h'⟩ := two_choices hp (by omega)
  exact ⟨a, b, fun e => h ((factor_edges hφ _ _ _).mp e),
    fun e => h' (by simpa using (factor_edges hφ _ _ _).mp e)⟩
