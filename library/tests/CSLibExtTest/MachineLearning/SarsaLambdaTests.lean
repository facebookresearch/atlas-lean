/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SarsaLambda
import Mathlib.Tactic.NormNum

/-!
# Tests for SARSA(λ) with accumulating eligibility traces

States and actions are `Fin 3` and `Fin 2`, and the action values `Q` vanish except
`Q(1, 0) = 1`.

* A trial through `(0, 0)` with reward `0` and then `(1, 0)` with reward `3`, at `α = 1/2` and
  `λ = 1/2`, has the errors `δ₁ = 1` and `δ₂ = 2`. Computed from the definition, it ends with
  `Q(0, 0) = 1/2 + 1/2 = 1`, `Q(1, 0) = 2`, and every other value unchanged, as the closed form
  `sarsaLambdaTrial_pair` says.
* With `λ = 0` the first value moves by `α δ₁` only; with `λ = 1` by `α (δ₁ + δ₂)`, the update
  towards the trial's return `r₁ + r₂`.
* The traces accumulate: a trial visiting `(0, 0)` twice, with rewards `0` and `1`, at `α = 1` and
  `λ = 1/2`, raises the trace of `(0, 0)` to `3/2` at the second step and ends with
  `Q(0, 0) = 3/2`.
-/

open Cslib.MachineLearning.SarsaLambda

namespace CSLibExtTest.MachineLearning.SarsaLambdaTests

-- The action values: `1` at `(1, 0)` and `0` elsewhere.
private noncomputable def q₀ : Fin 3 × Fin 2 → ℝ := fun p => if p = (1, 0) then 1 else 0

/-- The errors of the trial are `δ₁ = 1` and `δ₂ = 2`. -/
example : sarsaLambdaErrors (1 / 2) (1 / 2) [((0 : Fin 3), (0 : Fin 2), 0), (1, 0, 3)] q₀ 0 =
    [1, 2] := by
  rw [sarsaLambdaErrors_pair _ _ (by decide)]
  norm_num [q₀]

/-- The trial from the definition: `Q(0, 0) = 1`, `Q(1, 0) = 2`, `Q(2, 1) = 0`. -/
example :
    sarsaLambdaTrial (1 / 2) (1 / 2) [((0 : Fin 3), (0 : Fin 2), 0), (1, 0, 3)] q₀ (0, 0) = 1 ∧
    sarsaLambdaTrial (1 / 2) (1 / 2) [((0 : Fin 3), (0 : Fin 2), 0), (1, 0, 3)] q₀ (1, 0) = 2 ∧
    sarsaLambdaTrial (1 / 2) (1 / 2) [((0 : Fin 3), (0 : Fin 2), 0), (1, 0, 3)] q₀ (2, 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [sarsaLambdaTrial, sarsaLambdaEpisode, sarsaLambdaNext, Function.update_apply, q₀]

/-- The closed form gives the same three values. -/
example :
    sarsaLambdaTrial (1 / 2) (1 / 2) [((0 : Fin 3), (0 : Fin 2), 0), (1, 0, 3)] q₀ (0, 0) = 1 ∧
    sarsaLambdaTrial (1 / 2) (1 / 2) [((0 : Fin 3), (0 : Fin 2), 0), (1, 0, 3)] q₀ (1, 0) = 2 ∧
    sarsaLambdaTrial (1 / 2) (1 / 2) [((0 : Fin 3), (0 : Fin 2), 0), (1, 0, 3)] q₀ (2, 1) = 0 := by
  rw [sarsaLambdaTrial_pair _ _ (by decide)]
  norm_num [q₀]

/-- With `λ = 0` the first value moves by `α δ₁ = 1/2` only. -/
example : sarsaLambdaTrial (1 / 2) 0 [((0 : Fin 3), (0 : Fin 2), 0), (1, 0, 3)] q₀ (0, 0) =
    1 / 2 := by
  rw [sarsaLambdaTrial_pair _ _ (by decide)]
  norm_num [q₀]

/-- With `λ = 1` the first value moves by `α (δ₁ + δ₂) = α (r₁ + r₂ - Q(0, 0)) = 3/2`. -/
example : sarsaLambdaTrial (1 / 2) 1 [((0 : Fin 3), (0 : Fin 2), 0), (1, 0, 3)] q₀ (0, 0) =
    3 / 2 := by
  rw [sarsaLambdaTrial_pair _ _ (by decide)]
  norm_num [q₀]

/-- With `λ = 0` each step updates its own pair: the episode from `(0, 0)` is the one-step
update of `Q(0, 0)` followed by the rest of the episode. -/
example : sarsaLambdaEpisode (1 / 2) 0 [((0 : Fin 3), (0 : Fin 2), 0), (1, 0, 3)] q₀ 0 =
    sarsaLambdaEpisode (1 / 2) 0 [(1, 0, 3)] (Function.update q₀ (0, 0) (1 / 2)) 0 := by
  rw [sarsaLambdaEpisode_cons_zero]
  norm_num [sarsaLambdaNext, q₀]

/-- A trial visiting `(0, 0)` twice: the trace there accumulates to `1/2 + 1`, so
`Q(0, 0) = 1 · 1 · 3/2`. -/
example : sarsaLambdaTrial 1 (1 / 2) [((0 : Fin 3), (0 : Fin 2), 0), (0, 0, 1)] 0 (0, 0) =
    3 / 2 := by
  norm_num [sarsaLambdaTrial, sarsaLambdaEpisode, sarsaLambdaNext, Function.update_apply]

end CSLibExtTest.MachineLearning.SarsaLambdaTests
