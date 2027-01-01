/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.EntropyRegularizedNPG
import Mathlib.Tactic

/-! # Tests for entropy-regularized natural policy gradient on one state

* Rewards $(1, 1/2, 0)$ on three answers, temperature $\tau = 1/2$, start $\theta_0 = 0$.
* Step $\eta = 2$ ($\eta\tau = 1$): one step reaches the optimal policy.
* Step $\eta = 1$ ($\eta\tau = 1/2$): with the spread $D = 2$ of $\theta_0 - r/\tau$, the relative
  entropy after $t$ steps is at most $(1/4)^t/2$, and the policies converge.
* Step $\eta = 4$ ($\eta\tau = 2$): the uniform law at even steps and $\mathrm{softmax}(4r)$ at odd
  steps.
* Step $\eta = 5$ ($\eta\tau = 5/2$): the first answer gets probability tending to $1$ at odd steps,
  the last answer at even steps; the proximal step at $\eta = 5$ converges.

The logits are defined by the update itself, so every hypothesis of the theorems is proved; no
hypothesis is assumed. -/

namespace CSLibExtTest.MachineLearning.EntropyRegularizedNPG

open Cslib.MachineLearning.EntropyRegularizedNPG Real Filter Topology

-- The rewards of three answers.
private noncomputable def r : Fin 3 → ℝ := ![1, 1 / 2, 0]

-- The temperature.
private noncomputable def τ : ℝ := 1 / 2

-- The logits of the regularized natural policy gradient with step `η`, from `θ₀ = 0`.
private noncomputable def logits (η : ℝ) : ℕ → Fin 3 → ℝ
  | 0 => 0
  | t + 1 => fun y => (1 - η * τ) * logits η t y + η * r y

-- The logits solve the affine recurrence of the update.
private theorem isAffine (η : ℝ) (y : Fin 3) :
    MathlibExt.AffineRecurrence.IsAffineRecurrence (1 - η * τ) (η * r y)
      fun t => logits η t y :=
  fun _ => rfl

private theorem hτ : 0 < τ := by norm_num [τ]

-- At `η = 2`, so `ητ = 1`, one step reaches the optimum `softmax (r / τ)`.
example : softmax (logits 2 1) = softmax fun y => r y / τ := by
  congr 1
  funext y
  rw [logits_eq hτ (by norm_num) (isAffine 2) 1 y]
  norm_num [τ]

-- At `η = 1`, so `ητ = 1/2`: the spread of `θ₀ - r/τ = (-2, -1, 0)` is `2`, and the relative
-- entropy to the optimum after `t` steps is at most `(1/4)^t / 2`.
example (t : ℕ) :
    ∑ y, softmax (logits 1 t) y * log (softmax (logits 1 t) y / softmax (fun y => r y / τ) y) ≤
      (1 / 4) ^ t / 2 := by
  have h := kl_le hτ (by norm_num) (isAffine 1) (D := 2) (fun a b => by
    fin_cases a <;> fin_cases b <;> norm_num [logits, r, τ]) t
  have hc : (1 - 1 * τ) ^ (2 * t) * 2 ^ 2 / 8 = (1 / 4) ^ t / 2 := by
    rw [pow_mul]
    norm_num [τ]
    ring
  rwa [hc] at h

-- At `η = 1` the probabilities converge to the optimum.
example (y : Fin 3) :
    Tendsto (fun t => softmax (logits 1 t) y) atTop (𝓝 (softmax (fun y => r y / τ) y)) :=
  tendsto_softmax hτ (by norm_num) (by norm_num [τ]) (isAffine 1) y

-- At `η = 4`, so `ητ = 2`: the uniform law at even steps and `softmax (4 r)` at odd steps.
example (k : ℕ) :
    softmax (logits 4 (2 * k)) = (fun _ => 1 / 3) ∧
      softmax (logits 4 (2 * k + 1)) = softmax fun y => 4 * r y := by
  have h := softmax_of_two hτ (by norm_num [τ]) (isAffine 4) rfl k
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  funext y
  norm_num [τ]
  ring

-- At `η = 5`, so `ητ = 5/2`: after odd numbers of steps the best answer gets probability tending
-- to `1`, after even numbers the worst answer.
example :
    Tendsto (fun k => softmax (logits 5 (2 * k + 1)) 0) atTop (𝓝 1) ∧
      Tendsto (fun k => softmax (logits 5 (2 * k)) 2) atTop (𝓝 1) :=
  tendsto_best_worst hτ (by norm_num [τ]) (isAffine 5) rfl
    (fun y hy => by fin_cases y <;> norm_num [r] at *)
    (fun y hy => by fin_cases y <;> norm_num [r] at *)

-- The proximal step at `η = 5` converges.
private noncomputable def proximal (η : ℝ) : ℕ → Fin 3 → ℝ
  | 0 => 0
  | t + 1 => fun y => 1 / (1 + η * τ) * proximal η t y + η * r y / (1 + η * τ)

example (y : Fin 3) :
    Tendsto (fun t => softmax (proximal 5 t) y) atTop (𝓝 (softmax (fun y => r y / τ) y)) :=
  tendsto_softmax_proximal hτ (by norm_num) (fun _ _ => rfl) y

end CSLibExtTest.MachineLearning.EntropyRegularizedNPG
