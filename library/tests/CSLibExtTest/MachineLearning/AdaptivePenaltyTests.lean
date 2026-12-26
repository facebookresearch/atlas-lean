/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.AdaptivePenalty
import Mathlib.Tactic

/-!
# The adaptive KL penalty: tests

* A case where the rule works: `k(β) = 1/β²`, the target `κ = 1`, the factor `2` and the band
  `2`, so that `k(β) = 4 k(2β) = b² k(mβ)` and no change jumps over the band. From `β₀ = 1/8`
  (`k = 64`) the band `[1/2, 2]` is reached after at most `3` changes, at `β = 1`.
* The cycle of the example: the coefficient is `1` after an even number of steps and `2` after an
  odd number.
-/

namespace CSLibExtTest.MachineLearning.AdaptivePenaltyTests

open Cslib.MachineLearning.AdaptivePenalty

/-! ### A case where the rule works -/

-- The divergence `1/β²`.
private noncomputable def inv2 (β : ℝ) : ℝ := 1 / β ^ 2

example : 1 / 2 ≤ inv2 ((adaptStep inv2 2 2 1)^[3] (1 / 8)) ∧
    inv2 ((adaptStep inv2 2 2 1)^[3] (1 / 8)) ≤ 2 := by
  have h := (adaptStep_iterate inv2 (m := 2) (b := 2) (κ := 1) (β₀ := 1 / 8) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.2.1 (fun β hβ ↦ by
      simp only [inv2]
      field_simp
      ring_nf
      rfl)
  have h3 := h.2.2.1 (fun x hx y _ hxy ↦ by
      simp only [inv2]
      exact one_div_le_one_div_of_le (pow_pos hx 2) (pow_le_pow_left₀ (le_of_lt hx) hxy 2))
    1 3 one_pos (by norm_num [inv2]) (by norm_num) (by norm_num [inv2])
  simpa using h3

/-! ### The cycle -/

example : (adaptStep exampleDiv 2 (3 / 2) (1 / 10))^[4] 1 = 1 ∧
    (adaptStep exampleDiv 2 (3 / 2) (1 / 10))^[5] 1 = 2 :=
  ⟨(klDiv_optimalPolicy_cycle.2.2 2).1, (klDiv_optimalPolicy_cycle.2.2 2).2.1⟩

end CSLibExtTest.MachineLearning.AdaptivePenaltyTests
