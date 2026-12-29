/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SampledPolicyGradientProgress

/-!
# Tests for sampled policy gradient with a constant step size

* Two answers with rewards $(1, 0)$ and preferences $0$: the expected squared norm of the unscaled
  sampled gradient is $1/4$, $1 - \sum_i \pi_i^2 = 1/2$, $\sum_i \pi_i|r_i - J| = 1/2$ and $\|\nabla
  J\|^2 = 1/8$.
* The same answers with the step size $1/48 = D/(24K)$, $D = 1$, $K = 2$: the average value after
  the step is at least $1/2 + 1/768$.
* Rewards $(1, 0)$ and preferences $(\log 99, 0)$, so that $\pi = (99/100, 1/100)$: the expected
  squared norm of the unscaled sampled gradient is $99/500000$, $1 - \sum_i \pi_i^2 = \sum_i
  \pi_i|r_i - J| = 99/5000$ and $\|\nabla J\|^2 = 9801/50000000$.
* Rewards $(1, 1/2)$, preferences $(\log 9, 0)$ and the step size $10 \log 2$: the average value
  after the step is below the value.

Every hypothesis of the theorems used is proved in the examples.
-/

namespace CSLibExtTest.SampledPolicyGradientProgress

open Finset Real Cslib.MachineLearning.SampledPolicyGradientProgress

-- The softmax of the zero preferences on two answers.
private theorem softmax_zero_two (i : Fin 2) : softmax (0 : Fin 2 → ℝ) i = 1 / 2 := by
  simp [softmax]

-- The softmax of the preferences `(log 99, 0)`.
private theorem softmax_vertex :
    softmax ![log 99, 0] 0 = 99 / 100 ∧ softmax ![log 99, 0] 1 = 1 / 100 := by
  have h0 : softmax ![log 99, 0] 0 = 99 / 100 := by
    simp only [softmax, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      exp_log (by norm_num : (0 : ℝ) < 99), exp_zero]
    norm_num
  refine ⟨h0, ?_⟩
  have := sum_softmax ![log 99, 0]
  rw [Fin.sum_univ_two, h0] at this
  linarith

/-- Two answers with rewards `(1, 0)` and preferences `0`: the expected squared norm of the unscaled
sampled gradient is `1/4`, `1 - Σ π_i^2 = 1/2`, `Σ π_i |r_i - J| = 1/2` and `‖∇J‖^2 = 1/8`. -/
example :
    ∑ a, softmax (0 : Fin 2 → ℝ) a * ∑ i, (![1, 0] a * ((Pi.single a (1 : ℝ) : Fin 2 → ℝ) i -
      softmax 0 i)) ^ 2 = 1 / 4 ∧
    1 - ∑ i, softmax (0 : Fin 2 → ℝ) i ^ 2 = 1 / 2 ∧
    ∑ i, softmax (0 : Fin 2 → ℝ) i * |![1, 0] i - ![1, 0] ⬝ᵥ softmax 0| = 1 / 2 ∧
    ∑ i, valueGradient ![1, 0] (0 : Fin 2 → ℝ) i ^ 2 = 1 / 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_two, softmax_zero_two, valueGradient_eq, dotProduct, Pi.single_apply] <;>
    norm_num

-- The rewards `(1, 0)` are at distance `1`.
private theorem gap_one : ∀ a b : Fin 2, a ≠ b → (1 : ℝ) ≤ |![1, 0] a - ![1, 0] b| := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

/-- Two answers with rewards `(1, 0)`, preferences `0` and the step size `η = 1/48 = D/(24K)` with
`D = 1` and `K = 2`: the average value after the step is at least `1/2 + (η/2)(1/8) = 1/2 + 1/768`.
-/
example : 1 / 2 + 1 / 768 ≤ ∑ a, softmax (0 : Fin 2 → ℝ) a *
    (![1, 0] ⬝ᵥ softmax (sampledStep (1 / 48) ![1, 0] 0 a)) := by
  have h := expected_progress (r := ![1, 0]) (D := 1) (η := 1 / 48)
    (fun a ↦ by fin_cases a <;> simp) gap_one (by norm_num) (by norm_num) 0
  have hJ : ![1, 0] ⬝ᵥ softmax (0 : Fin 2 → ℝ) = 1 / 2 := by
    simp [dotProduct, Fin.sum_univ_two, softmax_zero_two]
  have hN : ∑ i, valueGradient ![1, 0] (0 : Fin 2 → ℝ) i ^ 2 = 1 / 8 := by
    simp [Fin.sum_univ_two, softmax_zero_two, valueGradient_eq, dotProduct]
    norm_num
  rw [hJ, hN] at h
  linarith

/-- Two answers with rewards `(1, 0)` and preferences `(log 99, 0)`, so that `π = (99/100, 1/100)`:
the expected squared norm of the unscaled sampled gradient is `99/500000`, `1 - Σ π_i^2 = 99/5000`,
`Σ π_i |r_i - J| = 99/5000` and `‖∇J‖^2 = 9801/50000000`. -/
example :
    ∑ a, softmax ![log 99, 0] a * ∑ i, (![1, 0] a * ((Pi.single a (1 : ℝ) : Fin 2 → ℝ) i -
      softmax ![log 99, 0] i)) ^ 2 = 99 / 500000 ∧
    1 - ∑ i, softmax ![log 99, 0] i ^ 2 = 99 / 5000 ∧
    ∑ i, softmax ![log 99, 0] i * |![1, 0] i - ![1, 0] ⬝ᵥ softmax ![log 99, 0]| = 99 / 5000 ∧
    ∑ i, valueGradient ![1, 0] ![log 99, 0] i ^ 2 = 9801 / 50000000 := by
  obtain ⟨h0, h1⟩ := softmax_vertex
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_two, h0, h1, valueGradient_eq, dotProduct, Pi.single_apply] <;>
    norm_num [abs_of_pos]

/-- Two answers with rewards `(1, 1/2)`, preferences `(log 9, 0)` and the step size `10 log 2`: the
average value after the step is below the value. -/
example : ∑ a, softmax ![log 9, 0] a *
      (![1, 1 / 2] ⬝ᵥ softmax (sampledStep (10 * log 2) ![1, 1 / 2] ![log 9, 0] a)) <
    ![1, 1 / 2] ⬝ᵥ softmax ![log 9, 0] :=
  large_step_example.2.2.2

end CSLibExtTest.SampledPolicyGradientProgress
