/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.FrozenConfidenceWidths

/-!
# Tests for the sum of confidence widths frozen at the start of an episode

* One value visited in every round, episodes of one round and $c = 1$: the radius of episode $k$
  is $1/\sqrt{\max(1, k)}$, and the first $4$ clipped radii sum to at most $2 + 2\sqrt 8$.
* One state and one action, $m = 2$ episodes of $\tau = 2$ rounds: the count at the start of episode
  $k$ is $2k$, and the radii of the second theorem sum to at most $4 + 2\sqrt{112 \log 16}$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.FrozenConfidenceWidthsTests

open Finset Cslib.Algorithms.Lean.MarkovDecision

/-- One value, episodes of one round, $c = 1$: the radii $1/\sqrt{\max(1, k)}$, $k < 4$. -/
example : ∑ k ∈ range 4, ∑ _t ∈ Ico (k * 1) (k * 1 + 1),
    min (√(1 / max 1 (k : ℝ))) 1 ≤ 2 + 2 * √8 := by
  have h := sum_min_frozenWidth_le (fun _ : ℕ ↦ ()) 4 1 zero_le_one
    (fun k _ ↦ √(1 / max 1 (k : ℝ))) (fun k _ p ↦ by simp)
  norm_num at h ⊢
  exact h

/-- One state and one action, two episodes of two rounds: the radii of the second theorem. -/
example (x : ℕ → Unit × Unit) : ∑ k ∈ range 2, ∑ _t ∈ Ico (k * 2) (k * 2 + 2),
    min (√(14 * Real.log (4 * (k * 2 + 1)) / max 1 ((k * 2 : ℕ) : ℝ))) 1 ≤
      4 + 2 * √(112 * Real.log 16) := by
  have hcard : ∀ n t, ((range n).filter (x · = x t)).card = n := fun n t ↦ by
    rw [filter_true_of_mem fun u _ ↦ Subsingleton.elim (x u) (x t), card_range]
  have h := sum_min_episodeStartWidth_le x 2 2
  simp only [hcard, Fintype.card_unit, Nat.cast_one, mul_one, Nat.cast_ofNat] at h
  have e2 : (2 : ℝ) * (14 * Real.log (2 * 2 * (2 * 2))) * (2 * 2) = 112 * Real.log 16 := by
    norm_num; ring
  have e3 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [e2, e3] at h
  exact h

end CSLibExtTest.Algorithms.Lean.MDP.FrozenConfidenceWidthsTests
