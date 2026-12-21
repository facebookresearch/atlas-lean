/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.CarLike

/-!
# Boundary cases for the car-like robot
-/

open Real MathlibExt.Analysis.Control.CarLike

-- At rest the steering angle is not identifiable, but the only attainable rate is zero.
example {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) (hd : δ < π / 2) (ω : ℝ) :
    (∃ ψ : ℝ, |ψ| ≤ δ ∧ ω = 0 * tan ψ / ℓ) ↔ ω = 0 := by
  rw [exists_steering_iff hℓ hδ hd]
  simp

-- Unit wheelbase and a π/4 steering limit: a clockwise unit circle is executable.
example : ∃ u : ℝ → ℝ, ∀ t : ℝ, |u t| ≤ π / 4 ∧
    HasDerivAt (fun z => -z) (tan (u t)) t ∧
    HasDerivAt (fun z => sin z) (cos t) t ∧ HasDerivAt (fun z => cos z) (-sin t) t := by
  have hp : 0 < π / 4 := by positivity
  have hd : π / 4 < π / 2 := by linarith
  have dθ : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (fun z => -z) (1 / (-1 : ℝ)) t := by
    intro t _
    rw [one_div, inv_neg, inv_one]
    exact (hasDerivAt_id' t).neg
  simpa using (circularArc_iff one_pos hp hd (r := -1) (by norm_num) 0 0
    (v := fun _ => 1) dθ ⟨0, Set.mem_univ _, one_ne_zero⟩).2 (by simp [tan_pi_div_four])

-- A tighter turn is not attainable, even in reverse.
example : ¬ ∃ ψ : ℝ, |ψ| ≤ π / 4 ∧ (2 : ℝ) = -1 * tan ψ / 1 := by
  rw [exists_steering_iff one_pos (by positivity) (by linarith [pi_pos])]
  norm_num [tan_pi_div_four]

-- The lateral bracket points along positive y at zero heading and zero steering.
example : VectorField.lieBracket ℝ (fields 1 0)
    (VectorField.lieBracket ℝ (fields 1 0) (fields 1 1)) 0 = ![0, 0, 1, 0] := by
  rw [second_bracket (by simp; positivity)]
  simp
