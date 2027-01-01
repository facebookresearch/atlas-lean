/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.GameTree.RandomLeafThreshold
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for random game trees

* Binary trees: the threshold is `(√5 - 1)/2`, and leaves won with probability `0.6` and `0.63`
  give root win probabilities tending to `0` and to `1`.
* Binary trees with leaves won with probability `1/2`: `P_1 = 7/16`.
* One move per position: the root win probability is `p` at every depth.
* Leaves surely lost or surely won, with at least one move in every position: the root is surely
  lost or surely won.
* No moves: MAX cannot move and loses.
-/

namespace CSLibExtTest.Algorithms.Lean.GameTree.RandomLeafThreshold

open Cslib.Algorithms.Lean.GameTree.RandomLeafThreshold Filter Topology

/-- **For binary trees the number $(\sqrt5 - 1)/2$ lies in $(0, 1)$ and solves
$\xi^2 + \xi = 1$.** -/
theorem golden_threshold :
    0 < (Real.sqrt 5 - 1) / 2 ∧ (Real.sqrt 5 - 1) / 2 < 1 ∧
      ((Real.sqrt 5 - 1) / 2) ^ 2 + (Real.sqrt 5 - 1) / 2 = 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith [h5]

/-- **For binary trees with leaves that are independent wins with probability $0.6$, the
probability that the first player wins at the root tends to $0$; with probability $0.63$ it tends to
$1$.** -/
theorem binary_below_and_above :
    Tendsto (fun d => winProb 2 (6 / 10) d) atTop (𝓝 0) ∧
      Tendsto (fun d => winProb 2 (63 / 100) d) atTop (𝓝 1) := by
  obtain ⟨h0, h1, hξ⟩ := golden_threshold
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlo : (6 / 10 : ℝ) < (Real.sqrt 5 - 1) / 2 := by
    nlinarith [Real.sqrt_nonneg 5]
  have hhi : (Real.sqrt 5 - 1) / 2 < 63 / 100 := by
    nlinarith [Real.sqrt_nonneg 5]
  exact ⟨(tendsto_winProb le_rfl h0 h1 hξ (by norm_num) (by norm_num)).2.1 hlo,
    (tendsto_winProb le_rfl h0 h1 hξ (by norm_num) (by norm_num)).1 hhi⟩

/-- **For binary trees with leaves won with probability $1/2$, the probability that the first player
wins at the root of the tree with two levels is $7/16$.** -/
theorem binary_half_one_level : winProb 2 (1 / 2) 1 = 7 / 16 := by
  rw [(winProb_succ 2 (1 / 2) 0).2.2, (winProb_succ 2 (1 / 2) 0).2.1, levelMap]
  norm_num

/-- **With one move per position, the probability that the first player wins at the root is $p$ at
every depth.** -/
theorem one_move (p : ℝ) (d : ℕ) : winProb 1 p d = p := by
  induction d with
  | zero => exact (winProb_succ 1 p 0).2.1
  | succ d ih =>
    rw [(winProb_succ 1 p d).2.2, ih, levelMap]
    ring

/-- **For a branching $b \ge 1$, leaves surely lost give a root surely lost, and leaves surely won
give a root surely won.** -/
theorem sure_leaves {b : ℕ} (hb : 1 ≤ b) (d : ℕ) : winProb b 0 d = 0 ∧ winProb b 1 d = 1 := by
  have hb0 : b ≠ 0 := by omega
  induction d with
  | zero => exact ⟨(winProb_succ b 0 0).2.1, (winProb_succ b 1 0).2.1⟩
  | succ d ih =>
    rw [(winProb_succ b 0 d).2.2, (winProb_succ b 1 d).2.2, ih.1, ih.2, levelMap, levelMap]
    simp [zero_pow hb0]

/-- **With no moves, the first player cannot move at the root and loses: the probability that the
first player wins at the root of the tree with two levels is $0$.** -/
theorem no_moves (p : ℝ) : winProb 0 p 1 = 0 := by
  rw [(winProb_succ 0 p 0).2.2, levelMap]
  simp

end CSLibExtTest.Algorithms.Lean.GameTree.RandomLeafThreshold
