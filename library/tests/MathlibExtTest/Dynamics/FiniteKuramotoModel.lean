/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.FiniteKuramotoModel
import Mathlib.Tactic.NormNum

open scoped ContDiff

namespace WantedExt.Dynamics.FiniteKuramotoModel.Test

/-- Positive test for `kuramotoField_contDiff` with `N = 2`, `omega = ![1, -1]`, and `K = 2`:
evaluates the torus vector field `F` at coordinate `0` on `![0, Real.pi / 2]` and at the shifted
point `![2 * Real.pi, Real.pi / 2 + 2 * Real.pi]`, obtaining `2` in both cases. -/
example :
    ContDiff ℝ ∞ (kuramotoField 2 ![1, -1] 2) ∧
      ∃ F : (Fin 2 → Real.Angle) → (Fin 2 → ℝ),
        F (fun i => ↑(![0, Real.pi / 2] i)) 0 = 2 ∧
        F (fun i => ↑(![2 * Real.pi, Real.pi / 2 + 2 * Real.pi] i)) 0 = 2 ∧
        ContDiff ℝ ∞ (fun θ : Fin 2 → ℝ => F (fun i => ↑(θ i))) := by
  obtain ⟨hsmooth, F, hF_eq, hF_smooth⟩ :=
    kuramotoField_contDiff 2 le_rfl ![1, -1] 2 (by norm_num)
  refine ⟨hsmooth, F, ?_, ?_, hF_smooth⟩
  · rw [hF_eq]
    simp [kuramotoField, Fin.sum_univ_two, Real.sin_pi_div_two]
    norm_num
  · rw [hF_eq]
    simp [kuramotoField, Fin.sum_univ_two, Real.sin_pi_div_two]
    norm_num

/-- Non-descent test: replacing `Real.sin` by the non-periodic linear coupling `θ j - θ i`
produces a vector field on `ℝ^2` that does not descend to `(Fin 2 → Real.Angle) → (Fin 2 → ℝ)`. -/
example :
    ¬ ∃ F : (Fin 2 → Real.Angle) → (Fin 2 → ℝ),
      ∀ θ : Fin 2 → ℝ, F (fun i => ↑(θ i)) = fun i => ∑ j : Fin 2, (θ j - θ i) := by
  rintro ⟨F, hF⟩
  have h1 := congrFun (hF ![0, 0]) 0
  have h2 := congrFun (hF ![0, 2 * Real.pi]) 0
  have hang : (fun i : Fin 2 => (↑((![0, 0] : Fin 2 → ℝ) i) : Real.Angle)) =
      (fun i : Fin 2 => (↑((![0, 2 * Real.pi] : Fin 2 → ℝ) i) : Real.Angle)) := by
    funext i
    fin_cases i <;> simp [Real.Angle.coe_two_pi]
  rw [hang] at h1
  have heq : (∑ j : Fin 2, (![0, 0] j - ![0, 0] 0)) =
      (∑ j : Fin 2, (![0, 2 * Real.pi] j - ![0, 2 * Real.pi] 0)) := h1.symm.trans h2
  simp [Fin.sum_univ_two] at heq

end WantedExt.Dynamics.FiniteKuramotoModel.Test
