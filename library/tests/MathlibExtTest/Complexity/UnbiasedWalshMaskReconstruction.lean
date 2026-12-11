/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnbiasedWalshMaskReconstruction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} {I : Type*} [Fintype I] (mask : I → Finset (Fin n)) (p : I → ℝ)
    (hp : ∀ i, 0 < p i) (mass : ∑ i, p i = 1) (f : BoolCube n → ℝ)
    (vis : ∀ S, boolFourierCoeff n f S ≠ 0 → ∃ i, S ⊆ mask i) :
    ∃ g : I → BoolCube n → ℝ, (∀ i S, ¬ S ⊆ mask i → boolFourierCoeff n (g i) S=0) ∧
      ∀ x, (∑ i, p i*g i x)=f x := by
  exact ⟨_,(unbiased_walsh_mask_reconstruction mask p hp mass f vis).1⟩
