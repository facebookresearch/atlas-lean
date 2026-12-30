/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.LockerPuzzle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Tests for the locker puzzle

* For $2$ prisoners all succeed with probability $1/2$, and for $4$ prisoners with probability
  $5/12$.
* For $100$ prisoners all succeed with a probability between $0.311$ and $0.312$.
* The bound $1 - \log 2$ is greater than $0.3$.

The examples have no hypothesis.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.LockerPuzzle

open Equiv Finset MathlibExt.Combinatorics.Enumerative.LockerPuzzle

/-- For $2$ prisoners all succeed with probability $1/2$, and for $4$ prisoners with probability
$5/12$. -/
example : (#{σ : Perm (Fin (2 * 1)) | ∀ p, Function.minimalPeriod σ p ≤ 1} : ℝ) /
      (2 * 1).factorial = 1 / 2 ∧
    (#{σ : Perm (Fin (2 * 2)) | ∀ p, Function.minimalPeriod σ p ≤ 2} : ℝ) /
      (2 * 2).factorial = 5 / 12 := by
  refine ⟨?_, ?_⟩
  · rw [(card_forall_minimalPeriod_le 1).1]
    norm_num [Finset.sum_Ioc_succ_top]
  · rw [(card_forall_minimalPeriod_le 2).1]
    norm_num [Finset.sum_Ioc_succ_top]

/-- For $100$ prisoners all succeed with a probability between $0.311$ and $0.312$. -/
example : 0.311 < (#{σ : Perm (Fin (2 * 50)) | ∀ p, Function.minimalPeriod σ p ≤ 50} : ℝ) /
      (2 * 50).factorial ∧
    (#{σ : Perm (Fin (2 * 50)) | ∀ p, Function.minimalPeriod σ p ≤ 50} : ℝ) /
      (2 * 50).factorial < 0.312 := by
  rw [(card_forall_minimalPeriod_le 50).1]
  norm_num [Finset.sum_Ioc_succ_top]

/-- The bound $1 - \log 2$ is greater than $0.3$. -/
example : 0.3 < 1 - Real.log 2 := by
  have := Real.log_two_lt_d9
  linarith

end MathlibExtTest.Combinatorics.Enumerative.LockerPuzzle
