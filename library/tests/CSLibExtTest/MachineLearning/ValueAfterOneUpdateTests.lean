/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.ValueAfterOneUpdate
import Mathlib.Tactic.FinCases

/-!
# Tests for the value after one sampled policy-gradient step

* Two arms, $\theta = 0$, rewards $(1, 0)$ and $\eta = 1$, with $s = e^{1/2}/(e^{1/2} + e^{-1/2})$:
  the value after the step is $(s + 1/2)/2$, the change through the updated parameters is $(s(1 -
  s)/4 + 1/8, -(s(1 - s)/4 + 1/8))$ and the change through the law of the sample is $(s/4 - 1/8,
  -(s/4 - 1/8))$.
* $\eta = 0$: the two-term formula gives the gradient $\pi_\theta(i)(r(i) - J(\theta))$ of the
  value, for every nonempty finite set of arms.
* Equal rewards: the gradient of the value and both changes vanish, for every step size.
* Two arms with the rewards $(2, 1)$, $\theta = 0$ and $\eta = 4$: the change through the updated
  parameters and the full gradient have opposite signs in the first coordinate.

Assumed hypotheses: in the examples for every finite set of arms, the set is nonempty and has
decidable equality, and the rewards, the preferences, the common reward and the step size are
arbitrary reals. All other hypotheses are proved.
-/

namespace CSLibExtTest.ValueAfterOneUpdate

open Finset Real Cslib.MachineLearning.ValueAfterOneUpdate

-- The uniform softmax of the zero preferences on two arms.
private theorem softmax_zero_two (i : Fin 2) : softmax (0 : Fin 2 → ℝ) i = 1 / 2 := by
  simp [softmax]

-- On two arms the second weight is one minus the first.
private theorem softmax_one_two (z : Fin 2 → ℝ) : softmax z 1 = 1 - softmax z 0 := by
  have := sum_softmax z
  rw [Fin.sum_univ_two] at this
  linarith

-- The two sampled steps from the zero preferences with the rewards `(1, 0)` and `η = 1`.
private theorem steps :
    sampledStep 1 ![1, 0] 0 0 = ![1 / 2, -1 / 2] ∧ sampledStep 1 ![1, 0] 0 1 = 0 := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [sampledStep, softmax_zero_two]

/-- Two arms, `θ = 0`, rewards `(1, 0)` and `η = 1`: with
`s = e^{1/2}/(e^{1/2} + e^{-1/2})`, the value after the step is `(s + 1/2)/2`, the first term is
`(s(1 - s)/4 + 1/8, -(s(1 - s)/4 + 1/8))` and the second term is `(s/4 - 1/8, -(s/4 - 1/8))`. -/
example :
    valueAfterStep 1 ![1, 0] 0 = (softmax ![1 / 2, -1 / 2] 0 + 1 / 2) / 2 ∧
    paramTerm 1 ![1, 0] 0 0 =
      softmax ![1 / 2, -1 / 2] 0 * (1 - softmax ![1 / 2, -1 / 2] 0) / 4 + 1 / 8 ∧
    paramTerm 1 ![1, 0] 0 1 = -paramTerm 1 ![1, 0] 0 0 ∧
    samplingTerm 1 ![1, 0] 0 0 = softmax ![1 / 2, -1 / 2] 0 / 4 - 1 / 8 ∧
    samplingTerm 1 ![1, 0] 0 1 = -samplingTerm 1 ![1, 0] 0 0 ∧
    softmax ![1 / 2, -1 / 2] 0 = exp (1 / 2) / (exp (1 / 2) + exp (-1 / 2)) := by
  obtain ⟨h0, h1⟩ := steps
  set s := softmax ![(1 : ℝ) / 2, -1 / 2] 0 with hs
  have hs1 : softmax ![(1 : ℝ) / 2, -1 / 2] 1 = 1 - s := softmax_one_two _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [valueAfterStep, Fin.sum_univ_two, h0, h1, dotProduct, softmax_zero_two, hs1,
      ← hs, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [paramTerm, valueGradient, Fin.sum_univ_two, h0, h1, dotProduct, softmax_zero_two,
      hs1, ← hs, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [paramTerm, valueGradient, Fin.sum_univ_two, h0, h1, dotProduct, softmax_zero_two,
      hs1, ← hs, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [samplingTerm, Fin.sum_univ_two, h0, h1, dotProduct, softmax_zero_two, hs1, ← hs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  · simp only [samplingTerm, Fin.sum_univ_two, h0, h1, dotProduct, softmax_zero_two, hs1, ← hs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  · simp [hs, softmax, Fin.sum_univ_two]

/-- With `η = 0` the value after the step is the value, and the gradient of the value after the
step is the gradient `π_θ(i)(r(i) - J(θ))` of the value: the case `η = 0` of the two-term formula
gives the gradient of a softmax mean. -/
example {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] (r θ : A → ℝ) :
    HasFDerivAt (fun w ↦ r ⬝ᵥ softmax w) (dotL fun i ↦ softmax θ i * (r i - r ⬝ᵥ softmax θ)) θ := by
  have h := hasFDerivAt_valueAfterStep 0 r θ
  obtain ⟨hp, hs, -⟩ := samplingTerm_spec r θ
  rw [hp, hs, add_zero] at h
  have hf : valueAfterStep 0 r = fun w ↦ r ⬝ᵥ softmax w :=
    funext fun w ↦ (valueAfterStep_small_steps r w).1
  rw [hf] at h
  exact h

/-- Equal rewards: the gradient of the value vanishes, and so do both terms of the gradient of the
value after the step, for every step size. -/
example {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] (c η : ℝ) (θ : A → ℝ) :
    valueGradient (fun _ ↦ c) θ = 0 ∧ paramTerm η (fun _ ↦ c) θ = 0 ∧
      samplingTerm η (fun _ ↦ c) θ = 0 := by
  have hJ : ∀ z : A → ℝ, (fun _ ↦ c) ⬝ᵥ softmax z = c := fun z ↦ by
    rw [dotProduct, ← mul_sum, sum_softmax, mul_one]
  have hg : ∀ z : A → ℝ, valueGradient (fun _ ↦ c) z = 0 := fun z ↦ by
    funext i
    simp [valueGradient, hJ]
  refine ⟨hg θ, ?_, ?_⟩
  · funext i
    simp [paramTerm, hg]
  · funext i
    simp only [samplingTerm, hJ, Pi.zero_apply]
    have e : ∑ a, softmax θ a * c * ((Pi.single a (1 : ℝ) : A → ℝ) i - softmax θ i) =
        c * (∑ a, softmax θ a * (Pi.single a (1 : ℝ) : A → ℝ) i -
          (∑ a, softmax θ a) * softmax θ i) := by
      rw [sum_mul, mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ ↦ by ring
    have hδ : ∑ a, softmax θ a * (Pi.single a (1 : ℝ) : A → ℝ) i = softmax θ i := by
      rw [sum_eq_single i (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
      simp
    rw [e, hδ, sum_softmax, one_mul, sub_self, mul_zero]

/-- For rewards `(2, 1)`, `θ = 0` and `η = 4` the first term and the full gradient of the value
after the step have opposite signs in the first coordinate. -/
example : paramTerm 4 ![2, 1] 0 0 < 0 ∧
    0 < paramTerm 4 ![2, 1] 0 0 + samplingTerm 4 ![2, 1] 0 0 :=
  paramTerm_opposite_sign.2.2

end CSLibExtTest.ValueAfterOneUpdate
