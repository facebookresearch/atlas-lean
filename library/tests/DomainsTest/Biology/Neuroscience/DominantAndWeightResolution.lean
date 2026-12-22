/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.DominantAndWeightResolution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Checks for the dominant AND of three inputs with dominant input `0`: the LTUs with weights
`2, 1, 1` and threshold `3` and with weights `3, 2, 2` and threshold `5` compute it, the SLTU of
`dominantAnd_weight_ratio` fires on `(1, 0, 1)` and not on `(0, 1, 1)`, and no LTU with binary
weights computes it; and for four inputs, no LTU with binary weights computes it either. -/

@[expose] public section

open Domains.Biology.Neuroscience.DominantAndWeightResolution

namespace DomainsTest.Biology.Neuroscience.DominantAndWeightResolution

/-- The LTU with weights `2, 1, 1` and threshold `3` computes the dominant AND of three inputs with
dominant input `0`. -/
example : ltu ![2, 1, 1] 3 = dominantAnd (0 : Fin 3) := by
  obtain ⟨-, -, -, h4, -, -, -⟩ := dominantAnd_weight_ratio (n := 3) le_rfl 0
  convert h4 using 2
  funext i
  fin_cases i <;> norm_num

/-- The LTU with weights `3, 2, 2` and threshold `5` computes the dominant AND of three inputs with
dominant input `0`. -/
example : ltu ![3, 2, 2] 5 = dominantAnd (0 : Fin 3) := by
  funext X
  have hex : (∃ j : Fin 3, j ≠ 0 ∧ X j = true) ↔ X 1 = true ∨ X 2 = true := by
    constructor
    · rintro ⟨j, hj, hXj⟩
      fin_cases j
      · exact absurd rfl hj
      · exact Or.inl hXj
      · exact Or.inr hXj
    · rintro (h | h)
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
  simp only [ltu, dominantAnd, Fin.sum_univ_three, hex]
  cases X 0 <;> cases X 1 <;> cases X 2 <;> norm_num

/-- The SLTU of `dominantAnd_weight_ratio`, with three inputs and dominant input `0`, fires on
`(1, 0, 1)` and not on `(0, 1, 1)`. -/
example :
    sltu ![fun j => decide (j = (0 : Fin 3)), fun j => decide (j ≠ 0)] 2
        ![true, false, true] = true ∧
      sltu ![fun j => decide (j = (0 : Fin 3)), fun j => decide (j ≠ 0)] 2
        ![false, true, true] = false := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := dominantAnd_weight_ratio (n := 3) le_rfl 0
  rw [h6]
  decide

/-- No LTU with weights in `{0, 1}` computes the dominant AND of three inputs with dominant
input `0`. -/
example : ¬ ∃ (w : Fin 3 → ℝ) (Θ : ℝ), (∀ j, w j = 0 ∨ w j = 1) ∧ ltu w Θ = dominantAnd 0 :=
  (dominantAnd_weight_ratio le_rfl 0).2.2.2.2.2.2

/-- No LTU with weights in `{0, 1}` computes the dominant AND of four inputs with dominant
input `0`. -/
example : ¬ ∃ (w : Fin 4 → ℝ) (Θ : ℝ), (∀ j, w j = 0 ∨ w j = 1) ∧ ltu w Θ = dominantAnd 0 :=
  (dominantAnd_weight_ratio (by norm_num) 0).2.2.2.2.2.2

end DomainsTest.Biology.Neuroscience.DominantAndWeightResolution
