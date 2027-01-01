/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MixtureOfExpertsBalanceLoss
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for the load-balancing loss of experts

* With $64$ experts, $31$ given experts idle, some router probabilities, with each token
  going to an expert of largest probability, give the loss $2/33$.
* With $2$ tokens, $2$ experts, router probabilities $(3/4, 1/4)$ and $(1/4, 3/4)$ and each token
  going to its expert of largest probability, the routing is balanced and the loss is $1$; the sum
  of the squared shares is $1/2$.

Every hypothesis of the theorems is proved for these examples.
-/

namespace CSLibExtTest.MachineLearning.BalanceLoss

open Finset Cslib.MachineLearning.BalanceLoss

/-- With $64$ experts, $31$ given experts idle, some router probabilities, with each token
going to an expert of largest probability, give the loss $2/33$. -/
example : ∃ (p : Fin 1 × Fin 33 → Fin 31 ⊕ Fin 33 → ℝ) (r : Fin 1 × Fin 33 → Fin 31 ⊕ Fin 33),
    (∀ t i, 0 ≤ p t i) ∧ (∀ t, ∑ i, p t i = 1) ∧ (∀ t i, p t i ≤ p t (r t)) ∧
    (∀ t i, r t ≠ Sum.inl i) ∧ balanceLoss p r = 2 / 33 := by
  obtain ⟨p, r, h0, h1, hr, -, -, hidle, -, hL⟩ :=
    exists_balanceLoss_idle 31 (k := 33) (m := 1) (by norm_num) le_rfl
  refine ⟨p, r, h0, h1, hr, hidle, ?_⟩
  rw [hL]
  norm_num

-- the router probabilities of the two tokens
private noncomputable def twoTokens (t i : Fin 2) : ℝ := if t = i then 3 / 4 else 1 / 4

/-- With $2$ tokens, $2$ experts, router probabilities $(3/4, 1/4)$ and $(1/4, 3/4)$ and each token
going to its expert of largest probability, the loss is $1$ and the sum of the squared shares is
$1/2$. -/
example : balanceLoss twoTokens id = 1 ∧
    ∑ i : Fin 2, ((#{t : Fin 2 | id t = i} : ℝ) / 2) ^ 2 = 1 / 2 := by
  have hcount : ∀ i : Fin 2, #{t : Fin 2 | id t = i} = 1 := fun i => by
    rw [card_eq_one]
    exact ⟨i, by ext t; simp⟩
  refine ⟨balanceLoss_eq_one (fun t => ?_) fun i => ?_, ?_⟩
  · fin_cases t <;> simp [twoTokens, Fin.sum_univ_two] <;> norm_num
  · rw [hcount]
    simp
  · simp only [hcount, Fin.sum_univ_two]
    norm_num

end CSLibExtTest.MachineLearning.BalanceLoss
