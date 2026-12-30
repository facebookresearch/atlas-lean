/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.EquivalentRewardPreferences
import Mathlib.Tactic

/-!
# Tests for equivalent rewards and preferences

* On two prompts and three responses with rewards $0$, $\log 2$ and $2\log 2$, adding $5x - 1$ at
  the prompt $x$ leaves the Plackett–Luce probability of every ranking unchanged, and the
  Bradley–Terry preference of the third response over the first stays $4/5$.
* Doubling a reward on two responses, a change that depends on the response, changes a Bradley–Terry
  preference.
* With one response, every Plackett–Luce probability is $1$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.EquivalentRewardPreferences

open Real Cslib.MachineLearning

-- A reward on two prompts and three responses.
private noncomputable def r0 : Fin 2 × Fin 3 → ℝ := fun p => ((p.2 : ℕ) : ℝ) * log 2

-- The same reward shifted by a function of the prompt.
private noncomputable def r1 : Fin 2 × Fin 3 → ℝ := fun p => r0 p + 5 * ((p.1 : ℕ) : ℝ) - 1

-- The two rewards are equivalent.
private theorem equiv01 : rewardSetoid (Fin 2) (Fin 3) r1 r0 :=
  ⟨fun x => 5 * ((x : ℕ) : ℝ) - 1, fun x y => by simp only [r1]; ring⟩

/-- On two prompts and three responses with rewards $0$, $\log 2$ and $2\log 2$, adding $5x - 1$ at
the prompt $x$ leaves the Plackett–Luce probability of every ranking of the three responses
unchanged. -/
example (x : Fin 2) (τ : Equiv.Perm (Fin 3)) :
    plackettLuce r1 x ![0, 1, 2] τ = plackettLuce r0 x ![0, 1, 2] τ :=
  (plackettLuce_eq_of_rewardSetoid equiv01).1 x ![0, 1, 2] τ

/-- After the same shift, the Bradley–Terry preference of the third response over the first at the
second prompt is $4/5$. -/
example : bradleyTerry r1 1 2 0 = 4 / 5 := by
  rw [(plackettLuce_eq_of_rewardSetoid equiv01).2, bradleyTerry_eq_sigmoid]
  simp only [r0, Fin.val_two, Fin.val_zero]
  rw [sigmoid_def]
  norm_num
  rw [← log_rpow (by norm_num : (0 : ℝ) < 2), exp_neg, exp_log (by norm_num)]
  norm_num

/-- On one prompt and two responses with rewards $0$ and $1$, doubling the reward changes the
Bradley–Terry preference of the second response over the first. -/
example : bradleyTerry (fun p : Fin 1 × Fin 2 => ((p.2 : ℕ) : ℝ)) 0 1 0 ≠
    bradleyTerry (fun p : Fin 1 × Fin 2 => 2 * ((p.2 : ℕ) : ℝ)) 0 1 0 := by
  rw [bradleyTerry_eq_sigmoid, bradleyTerry_eq_sigmoid]
  norm_num

/-- With one response, every Plackett–Luce probability is $1$, for every reward. -/
example (r : Fin 2 × Fin 3 → ℝ) (x : Fin 2) (y : Fin 1 → Fin 3) (τ : Equiv.Perm (Fin 1)) :
    plackettLuce r x y τ = 1 := by
  have h := sum_plackettLuce r x y
  rw [Fintype.sum_unique] at h
  rw [Subsingleton.elim τ default]
  exact h

end CSLibExtTest.EquivalentRewardPreferences
