/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Complexity.BaselWordSampler

open ComplexityTheory.BaselWords Finset Real

-- Length one has two favorable tickets out of two; length four has five out of eight.
#guard (univ.filter (fun t ↦ keep 0 t)).card = 2
#guard (univ.filter (fun t ↦ keep 1 t)).card = 3
#guard (univ.filter (fun t ↦ keep 3 t)).card = 5
#guard keep 3 4 && !(keep 3 5)

-- At width four the accepted mass is 1/32, divided among sixteen possible binary words.
#guard (1 / 20 : ℚ) * (univ.filter (fun t ↦ keep 3 t)).card / 8 = 1 / 32
#guard (1 / 20 : ℚ) * (univ.filter (fun t ↦ keep 3 t)).card / 8 / 16 = 1 / 512

example : wordLaw ⟨2, 0⟩ = wordLaw ⟨2, 7⟩ := by rw [word_mass, word_mass]

example : (∑' j : Fin 8, wordLaw ⟨2, j⟩) = ENNReal.ofReal (6 / π ^ 2 / (3 : ℝ) ^ 2) := by
  convert width_mass 2 using 1; norm_num

example : HasSum (fun r : ℕ ↦ (1 - π ^ 2 / 12) ^ r *
    ((1 / (((3 : ℝ) + 1) * (3 + 2))) * (univ.filter (fun t ↦ keep 3 t)).card /
      (2 * (3 + 1)) / (2 : ℝ) ^ (3 + 1 : ℕ))) (wordLaw ⟨3, 7⟩).toReal :=
  first_accepted 3 7
