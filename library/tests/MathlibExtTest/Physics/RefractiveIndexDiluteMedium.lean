/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.RefractiveIndexDiluteMedium
import Mathlib.Tactic.NormNum

/-!
# Tests for the refractive index of a dilute medium of bound charges

One species with `N = q = m = 1`, `ε₀ = 1` and the frequency `ω = 1` has `A = 1 / 2`. With the
resonance `ω₀ = 2` and the damping `γ = 1`, the absorption part is
`(1 / 2) · 1 / ((4 - 1) ^ 2 + 1) = 1 / 20`, the same for the resonance `-2` of the general
theorem, and the intensity at depth `z = 2` is at most the incident one. Without damping and
below its resonance `2`, the species gives `n' > 1`, and as a free charge it gives
`n = 1 - 1 / 2 = 1 / 2`.
-/

namespace MathlibExtTest.Physics.RefractiveIndexDiluteMedium

open WantedExt.Physics MathlibExt.Physics

-- A damped species: the absorption part is `1 / 20`.
example :
    -(1 + ∑ _j : Fin 1, ((1 * 1 ^ 2 / (2 * 1 * 1) : ℝ) : ℂ) /
      (((2 ^ 2 - 1 ^ 2 : ℝ) : ℂ) + Complex.I * ((1 * 1 : ℝ) : ℂ))).im = 1 / 20 := by
  have h := refractive_index_dilute_medium (ι := Fin 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 2) (fun _ => 1) 1 1 (fun _ => zero_le_one) (fun _ => one_pos) (fun _ => zero_le_two)
    (fun _ => zero_le_one) one_pos one_pos (fun _ h => absurd h one_ne_zero)
  exact h.2.1.trans (by norm_num)

-- The general theorem allows the negative resonance `-2`, with the same absorption part.
example :
    -(1 + ∑ _j : Fin 1, ((1 * 1 ^ 2 / (2 * 1 * 1) : ℝ) : ℂ) /
      ((((-2) ^ 2 - 1 ^ 2 : ℝ) : ℂ) + Complex.I * ((1 * 1 : ℝ) : ℂ))).im = 1 / 20 := by
  have h := refractive_index_dilute_medium_of_real_resonances (ι := Fin 1) (fun _ => 1)
    (fun _ => 1) (fun _ => 1) (fun _ => -2) (fun _ => 1) 1 1 (fun _ => zero_le_one)
    (fun _ => one_pos) (fun _ => zero_le_one) one_pos one_pos (fun _ h => absurd h one_ne_zero)
  exact h.2.1.trans (by norm_num)

-- For the damped species and `c = 1`, the relative intensity at depth `z = 2` is at most `1`.
example :
    Complex.normSq (Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (((0 : ℝ) : ℂ) -
      (1 + ∑ _j : Fin 1, ((1 * 1 ^ 2 / (2 * 1 * 1) : ℝ) : ℂ) /
        (((2 ^ 2 - 1 ^ 2 : ℝ) : ℂ) + Complex.I * ((1 * 1 : ℝ) : ℂ))) * ((2 : ℝ) : ℂ) /
      ((1 : ℝ) : ℂ)))) ≤ 1 := by
  have h := refractive_index_dilute_medium (ι := Fin 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 2) (fun _ => 1) 1 1 (fun _ => zero_le_one) (fun _ => one_pos) (fun _ => zero_le_two)
    (fun _ => zero_le_one) one_pos one_pos (fun _ h => absurd h one_ne_zero)
  exact (h.2.2.2.1 1 one_pos).2.1 0 2 zero_le_two

-- An undamped species below its resonance `2` has `n' > 1`.
example :
    1 < (1 + ∑ _j : Fin 1, ((1 * 1 ^ 2 / (2 * 1 * 1) : ℝ) : ℂ) /
      (((2 ^ 2 - 1 ^ 2 : ℝ) : ℂ) + Complex.I * ((0 * 1 : ℝ) : ℂ))).re := by
  have h := refractive_index_dilute_medium (ι := Fin 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 2) (fun _ => 0) 1 1 (fun _ => zero_le_one) (fun _ => one_pos) (fun _ => zero_le_two)
    (fun _ => le_rfl) one_pos one_pos (fun _ _ => by norm_num)
  exact (h.2.2.2.2.1 (fun _ => rfl) (fun _ => one_lt_two) ⟨0, by norm_num⟩).1

-- A free charge has `n = 1 - 1 / 2 = 1 / 2`.
example :
    (1 + ∑ _j : Fin 1, ((1 * 1 ^ 2 / (2 * 1 * 1) : ℝ) : ℂ) /
      (((0 ^ 2 - 1 ^ 2 : ℝ) : ℂ) + Complex.I * ((0 * 1 : ℝ) : ℂ))) = 1 / 2 := by
  have h := refractive_index_dilute_medium (ι := Fin 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 0) (fun _ => 0) 1 1 (fun _ => zero_le_one) (fun _ => one_pos) (fun _ => le_rfl)
    (fun _ => le_rfl) one_pos one_pos (fun _ _ => one_ne_zero)
  refine (h.2.2.2.2.2 (fun _ => ⟨rfl, rfl⟩)).1.trans ?_
  norm_num

end MathlibExtTest.Physics.RefractiveIndexDiluteMedium
