/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.OneWayTrading
import Mathlib.Tactic.NormNum

/-!
# Tests for selling one unit at the reservation price

* For prices between $1$ and $100$, the reservation price $\sqrt{1 \cdot 100}$ is $10$ and the ratio
  $\sqrt{100/1}$ is $10$; on the prices $3$, $20$ and $80$ the rule sells at $20$, and
  $80 \le 10 \cdot 20$.
* A rule that waits for a price of $50$ sells at $1$ on the prices $49$ and $1$.
* For $m = M$ the ratio is $1$.

The third example assumes $0 < M$; the others have no hypothesis.
-/

namespace CSLibExtTest.Algorithms.Lean.Online.OneWayTrading

open Cslib.Algorithms.Lean.Online.OneWayTrading

/-- For prices between $1$ and $100$, the reservation price $\sqrt{1 \cdot 100}$ is $10$ and the
ratio $\sqrt{100/1}$ is $10$; on the prices $3$, $20$ and $80$ the rule sells at $20$, and
$80 \le 10 \cdot 20$. -/
example : Real.sqrt (1 * 100) = 10 ∧ Real.sqrt (100 / 1) = 10 ∧
    earnings (reservationRule 1 100) [] [3, 20, 80] = 20 ∧
    (80 : ℝ) ≤ Real.sqrt (100 / 1) * earnings (reservationRule 1 100) [] [3, 20, 80] := by
  have h10 : Real.sqrt (1 * 100) = 10 := by
    rw [show (1 : ℝ) * 100 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h10' : Real.sqrt (100 / 1) = 10 := by
    rw [show (100 : ℝ) / 1 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h100 : Real.sqrt 100 = 10 := by simpa using h10
  have he : earnings (reservationRule 1 100) [] [3, 20, 80] = 20 := by
    simp [earnings, reservationRule, h100]
    norm_num
  refine ⟨h10, h10', he, ?_⟩
  rw [he, h10']
  norm_num

/-- A rule that waits for a price of $50$ sells at $1$ on the prices $49$ and $1$. -/
example : earnings (fun _ a => decide ((50 : ℝ) ≤ a)) [] [49, 1] = 1 := by
  simp [earnings]
  norm_num

/-- For $m = M$ the ratio is $1$. -/
example {M : ℝ} (hM : 0 < M) : Real.sqrt (M / M) = 1 := by
  rw [div_self hM.ne', Real.sqrt_one]

end CSLibExtTest.Algorithms.Lean.Online.OneWayTrading
