/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SoftmaxBanditGradients
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

/-!
# Tests for the gradients of softmax bandit objectives

* Two arms with mean rewards `1` and `0` and equal preferences: each arm has probability `1/2`,
  and the gradient of the expected reward is `1/4` on the first arm and `-1/4` on the second.
* The preferences `q / τ` (and any shift of them) are a stationary point of the entropy-regularized
  objective, which is a global maximum there.
* With deterministic rewards on the two-arm example, the expected gradient-bandit update is `1/4`
  on the first arm both with the baseline `0` and with the baseline `1`.
-/

open Real MeasureTheory Cslib.MachineLearning.SoftmaxBandit

namespace CSLibExtTest.MachineLearning.SoftmaxBanditGradients

/-- Mean rewards `1` and `0`. -/
private def q2 : Fin 2 → ℝ := ![1, 0]

private theorem softmax_zero (a : Fin 2) : softmax (fun _ : Fin 2 => (0 : ℝ)) a = 1 / 2 := by
  simp [softmax]

/-- With equal preferences, the gradient of the expected reward is `1/4` on the first arm. -/
example : gradient 0 q2 (fun _ => 0) 0 = 1 / 4 := by
  obtain ⟨-, hg, -, -⟩ := gradientBandit_update q2 (fun _ => 0) 1 0
    (fun a => Measure.dirac (q2 a)) (fun a => integrable_dirac (by simp))
    (fun a => by simp)
  rw [hg, Fin.sum_univ_two]
  simp only [softmax_zero]
  norm_num [q2]

/-- … and `-1/4` on the second. -/
example : gradient 0 q2 (fun _ => 0) 1 = -1 / 4 := by
  obtain ⟨-, hg, -, -⟩ := gradientBandit_update q2 (fun _ => 0) 1 0
    (fun a => Measure.dirac (q2 a)) (fun a => integrable_dirac (by simp))
    (fun a => by simp)
  rw [hg, Fin.sum_univ_two]
  simp only [softmax_zero]
  norm_num [q2]

/-- The preferences `q / τ + c` are a stationary point of the entropy-regularized objective, where
it attains its maximum `τ log ∑ e^{q/τ}`. -/
example {ι : Type*} [Fintype ι] [Nonempty ι] (q : ι → ℝ) {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    (∀ a, gradient τ q (fun a => q a / τ + c) a = 0) ∧
      objective τ q (fun a => q a / τ + c) = τ * logSumExp (fun a => q a / τ) ∧
      ∀ H', objective τ q H' ≤ objective τ q (fun a => q a / τ + c) := by
  obtain ⟨h1, h2, h3⟩ := gradient_eq_zero_iff hτ q (fun a => q a / τ + c)
  have hstat : ∀ a, gradient τ q (fun a => q a / τ + c) a = 0 :=
    h1.2 (h2.2 ⟨c, fun a => by ring⟩)
  exact ⟨hstat, (h3 hstat).1, (h3 hstat).2.2⟩

/-- With deterministic rewards, the expected update on the first arm is `α/4` with baseline `0`. -/
example (α : ℝ) : ∑ a, softmax (fun _ : Fin 2 => (0 : ℝ)) a *
    ∫ r, α * (r - 0) * ((if a = 0 then 1 else 0) - softmax (fun _ : Fin 2 => (0 : ℝ)) 0)
      ∂Measure.dirac (q2 a) = α / 4 := by
  obtain ⟨-, hg, hu, -⟩ := gradientBandit_update q2 (fun _ => 0) α 0
    (fun a => Measure.dirac (q2 a)) (fun a => integrable_dirac (by simp))
    (fun a => by simp)
  rw [hu, hg, Fin.sum_univ_two]
  simp only [softmax_zero]
  norm_num [q2]
  ring

/-- … and also with baseline `1`. -/
example (α : ℝ) : ∑ a, softmax (fun _ : Fin 2 => (0 : ℝ)) a *
    ∫ r, α * (r - 1) * ((if a = 0 then 1 else 0) - softmax (fun _ : Fin 2 => (0 : ℝ)) 0)
      ∂Measure.dirac (q2 a) = α / 4 := by
  obtain ⟨-, hg, hu, -⟩ := gradientBandit_update q2 (fun _ => 0) α 1
    (fun a => Measure.dirac (q2 a)) (fun a => integrable_dirac (by simp))
    (fun a => by simp)
  rw [hu, hg, Fin.sum_univ_two]
  simp only [softmax_zero]
  norm_num [q2]
  ring

/-- The update leaves the sum of the preferences unchanged. -/
example (α b r : ℝ) (a : Fin 2) :
    ∑ a', α * (r - b) * ((if a = a' then 1 else 0) - softmax (fun _ : Fin 2 => (0 : ℝ)) a') = 0 :=
  (gradientBandit_update q2 (fun _ => 0) α b (fun a => Measure.dirac (q2 a))
    (fun a => integrable_dirac (by simp)) (fun a => by simp)).2.2.2 a r

end CSLibExtTest.MachineLearning.SoftmaxBanditGradients
