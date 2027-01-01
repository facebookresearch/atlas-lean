/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SleepingExperts

/-!
# Tests for the sleeping-experts algorithm

* Two experts, one round, only the first awake, with loss $1$: the learner suffers $1$, the
  weights stay $(1/2, 1/2)$, and the regret against the first expert, $0$, is within the bound.
* With every expert asleep in every round, the weights stay $1/N$ and the regret sums are empty.
-/

namespace CSLibExtTest.MachineLearning.SleepingExperts

open Finset Real Cslib.MachineLearning.SleepingExperts

private def A1 : ℕ → Finset (Fin 2) := fun _ => {0}

private def ℓ1 : ℕ → Fin 2 → ℝ := fun _ _ => 1

-- With one awake expert, the learner suffers that expert's loss.
example (η : ℝ) : learnerLoss η A1 ℓ1 0 = 1 := by
  simp [learnerLoss, weights, A1, ℓ1]

-- The weights stay at `1/2` after a round with one awake expert.
example (η : ℝ) (j : Fin 2) : weights η A1 ℓ1 1 j = 1 / 2 := by
  fin_cases j <;> simp [weights, step, A1, ℓ1]
  field_simp

-- The theorem instantiated: the regret against the first expert over one round.
example : ∑ t ∈ (range 1).filter (fun t => (0 : Fin 2) ∈ A1 t),
    (learnerLoss 1 A1 ℓ1 t - ℓ1 t 0) ≤
      log 2 / 1 + 1 * ((range 1).filter (fun t => (0 : Fin 2) ∈ A1 t)).card / 8 := by
  have h := (sum_weights_eq_one_and_regret_le (N := 2) (by norm_num) one_pos A1 ℓ1).2 1
    (fun _ _ _ _ => ⟨by norm_num [ℓ1], by norm_num [ℓ1]⟩) 0
  exact_mod_cast h

-- Every expert asleep: the weights stay `1/N`.
example {N : ℕ} (η : ℝ) (ℓ : ℕ → Fin N → ℝ) (t : ℕ) (j : Fin N) :
    weights η (fun _ => ∅) ℓ t j = 1 / N := by
  induction t with
  | zero => rfl
  | succ t ih => simp [weights, step, ih]

end CSLibExtTest.MachineLearning.SleepingExperts
