/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SpeedyQLearning

/-!
# Tests for the error decomposition of speedy Q-learning

* The first step: with `Q_{-1} = Q_0`, the update gives `Q_1 = T_0 Q_0`, and the decomposition at
  `k = 0` reads `Q_1 = T Q_0 + E_0`.
* Exact operators (`T_k = T`): the noise vanishes, and the bound is the deterministic rate
  `‖Q_k - Q*‖ ≤ γ ‖Q_0 - Q*‖ / ((1 - γ) k)`.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.SpeedyQLearning

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

-- The first step is one application of the first operator, and the decomposition at `k = 0`.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Tk : ℕ → (S × A → ℝ) → S × A → ℝ}
    {Q : ℕ → S × A → ℝ}
    (hQ : ∀ k : ℕ, Q (k + 1) = Q k + (1 / ((k : ℝ) + 1)) • (Tk k (Q (k - 1)) - Q k) +
      (1 - 1 / ((k : ℝ) + 1)) • (Tk k (Q k) - Tk k (Q (k - 1)))) :
    Q 1 = Tk 0 (Q 0) ∧ Q 1 = qBellman M γ (Q 0) + speedyNoise M γ Tk Q 0 := by
  have h0 := hQ 0
  simp only [Nat.cast_zero, zero_add, div_one, one_smul, sub_self, zero_smul, add_zero,
    Nat.zero_sub, add_sub_cancel] at h0
  refine ⟨h0, ?_⟩
  have h := (speedyQ_error_decomposition hM hγ0 hγ1 hQ).1 0
  simpa using h

-- Exact operators: no noise, and the deterministic rate.
example (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {Q : ℕ → S × A → ℝ}
    (hQ : ∀ k : ℕ, Q (k + 1) = Q k + (1 / ((k : ℝ) + 1)) • (qBellman M γ (Q (k - 1)) - Q k) +
      (1 - 1 / ((k : ℝ) + 1)) • (qBellman M γ (Q k) - qBellman M γ (Q (k - 1))))
    (k : ℕ) (hk : 1 ≤ k) :
    dist (Q k) (optimalQ M γ hM hγ0 hγ1) ≤
      γ * dist (Q 0) (optimalQ M γ hM hγ0 hγ1) / ((1 - γ) * k) := by
  have hnoise : ∀ j, speedyNoise M γ (fun _ => qBellman M γ) Q j = 0 := fun j => by
    simp [speedyNoise]
  have h := (speedyQ_error_decomposition hM hγ0 hγ1 (Tk := fun _ => qBellman M γ) hQ).2 k 0 hk
    (fun j _ => by rw [hnoise, norm_zero])
  simpa using h

end CSLibExtTest.Algorithms.Lean.MDP.SpeedyQLearning
