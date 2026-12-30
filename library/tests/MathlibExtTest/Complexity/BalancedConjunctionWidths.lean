/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedConjunctionWidths
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (k : I → ℕ)
    (hk : ∀ i, 0 < k i) (budget : (∑ i, k i) = Fintype.card I * 2)
    (j : I) (hj : k j ≠ 2) : (∏ i, (1 - p^(k i))) < (1-p^2)^(Fintype.card I) := by
  have h := balanced_conjunction_widths p hp k 2 (by decide) hk budget
  exact lt_of_le_of_ne h.1 (fun eq => hj (h.2.mp eq j))

-- Odd total width: moving a bit from widths `(1,4)` to `(2,3)` at `p = 1/2` gains `3/16`.
example : (1-(1/2:ℝ)^(1+1))*(1-(1/2)^3)-(1-(1/2)^1)*(1-(1/2)^(3+1)) = 3/16 ∧
    (0:ℝ) < 3/16 := by
  have h := two_block_transfer (1/2) ⟨by norm_num, by norm_num⟩ 1 3 (by decide)
  rw [h.1]; constructor <;> norm_num

-- The equality case for a constant-width family.
example {I : Type*} [Fintype I] (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (∏ _i : I, (1 - p^3)) = (1-p^3)^(Fintype.card I) :=
  ((balanced_conjunction_widths p hp (fun _ : I => 3) 3 (by decide) (fun _ => by decide)
    (by simp)).2).mpr fun _ => rfl
