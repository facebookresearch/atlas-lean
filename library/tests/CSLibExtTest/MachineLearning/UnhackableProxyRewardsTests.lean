/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.UnhackableProxyRewards

/-!
# Tests for proxy rewards

* Two answers with opposite rewards `r = (0, 1)` and `r' = (1, 0)`: near the uniform policy there
  is a hacking move.
* The proxy `r' = 2 r + 1` cannot be hacked.
* A constant proxy cannot be hacked.
* Two rewards that rank three answers in the same order: moving from a mixture to the middle answer
  hacks the proxy.
-/

open Convexity Finset MathlibExt.Probability.FiniteProbability

namespace Cslib.MachineLearning.UnhackableProxyRewards

/-! ### Two answers with opposite rewards -/

-- `(1, 0)` is not equivalent to `(0, 1)`.
private theorem not_equiv_swap :
    ¬ RewardEquiv (![0, 1] : Fin 2 → ℝ) ![1, 0] := by
  rintro ⟨a, b, ha, h⟩
  have h0 := h 0
  have h1 := h 1
  simp at h0 h1
  linarith

-- The uniform policy on two answers.
private noncomputable def uniform : StdSimplex ℝ (Fin 2) :=
  .ofWeights (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (by norm_num [Fin.sum_univ_two])

-- Near the uniform policy there is a hacking move.
example : ∃ π : StdSimplex ℝ (Fin 2), (∀ y, 0 < π.weights y) ∧
    (∀ y, |π.weights y - 1 / 2| ≤ 1 / 4) ∧
    expectation uniform.weights ![1, 0] < expectation π.weights ![1, 0] ∧
    expectation π.weights ![0, 1] < expectation uniform.weights ![0, 1] := by
  have h := exists_hack_near ⟨0, 1, by simp⟩ ⟨0, 1, by simp⟩ not_equiv_swap (π₀ := uniform)
    (fun y ↦ by simp [uniform]) (δ := 1 / 4) (by norm_num)
  simpa only [uniform, StdSimplex.ofWeights_weights] using h

/-! ### Equivalent and constant proxies -/

-- The proxy `2 r + 1` cannot be hacked.
example : Unhackable (![0, 1] : Fin 2 → ℝ) (fun y ↦ 2 * (![0, 1] : Fin 2 → ℝ) y + 1) := by
  have h := ((unhackable_iff (r := (![0, 1] : Fin 2 → ℝ))
    (r' := fun y ↦ 2 * (![0, 1] : Fin 2 → ℝ) y + 1)).1 ⟨0, 1, by simp⟩ ⟨0, 1, by simp⟩).1
  exact h.1 ⟨2, 1, by norm_num, fun _ ↦ rfl⟩

-- A constant proxy cannot be hacked.
example : Unhackable (![0, 1] : Fin 2 → ℝ) (fun _ ↦ 5) :=
  (unhackable_iff.2.1) fun _ _ ↦ rfl

/-! ### The same ranking is not enough -/

-- The proxy `(0, 2, 3)` of the true reward `(0, 1, 3)` can be hacked.
example : ¬ Unhackable (![0, 1, 3] : Fin 3 → ℝ) ![0, 2, 3] := by
  obtain ⟨-, π, π₀, -, -, h1, h2, h3, h4⟩ := sameRanking_hacked
  intro h
  have := h π₀ π (by rw [h1, h2]; norm_num)
  rw [h3, h4] at this
  norm_num at this

end Cslib.MachineLearning.UnhackableProxyRewards
