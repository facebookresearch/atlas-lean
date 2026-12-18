/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RandomLinearImage
import Mathlib.Tactic.NormNum

open Matrix Finset InformationTheory

namespace MathlibExtTest.InformationTheory.RandomLinearImage

-- All of F₂² includes zero and the dependent triple e₁,e₂,e₁+e₂. The lemma gives
-- probability at least 1/2 for any one-bit target, without discarding that input set.
example (z : Fin 1 → ZMod 2) :
    1 / 2 ≤ (#{A : Matrix (Fin 1) (Fin 2) (ZMod 2) | ∃ y : Fin 2 → ZMod 2, A *ᵥ y = z} : ℝ) /
      Fintype.card (Matrix (Fin 1) (Fin 2) (ZMod 2)) := by
  have h := uniform_binary_matrix_hit_probability_ge (N := 4) (d := 2) univ (by decide)
    (by simp [ZMod.card]) z
  norm_num at h ⊢
  exact h

-- Three of the four row matrices hit 1, but all four hit 0.
example : (#{A : Matrix (Fin 1) (Fin 2) (ZMod 2) | ∃ y : Fin 2 → ZMod 2, A *ᵥ y = 1} = 3) ∧
    (#{A : Matrix (Fin 1) (Fin 2) (ZMod 2) | ∃ y : Fin 2 → ZMod 2, A *ᵥ y = 0} = 4) := by
  decide +kernel

end MathlibExtTest.InformationTheory.RandomLinearImage
