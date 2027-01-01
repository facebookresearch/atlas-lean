/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.IntertemporalChoice.CommitmentDevice
import Mathlib.Tactic

/-! # Tests for a commitment device for a present-biased agent with one task

The examples take the last day $2$ and the weight $\beta = 1/2$. With costs $2, 3, 4$ the
sophisticated days are $0, 2, 2$, the value of commitment is $1/2$, and a device that fixes day
$1$ at the price $1/4$ is strictly preferred although day $1$ costs more than day $0$. With costs
$10, 3, 4$ the sophisticated days are $2, 2, 2$, the value of commitment is again $1/2$, and the
device that fixes day $1$ lowers the cost from $4$ to $3$. Every hypothesis is proved. -/

open Domains.Economics.IntertemporalChoice.CommitmentDevice

namespace DomainsTest.Economics.IntertemporalChoice.CommitmentDevice

-- The costs 2, 3, 4 on days 0, 1, 2, and 4 on every later day.
private noncomputable def costA (t : ℕ) : ℝ := if t = 0 then 2 else if t = 1 then 3 else 4

-- The costs 10, 3, 4 on days 0, 1, 2, and 4 on every later day.
private noncomputable def costB (t : ℕ) : ℝ := if t = 0 then 10 else if t = 1 then 3 else 4

/-- With costs $2, 3, 4$ and $\beta = 1/2$, the days $0, 2, 2$ satisfy the backward-induction
equations of the sophisticated agent, the value of commitment of day $0$ is $1/2$, and fixing day
$1$ at the price $1/4$ is strictly preferred, although day $1$ costs $3$ and day $0$ costs $2$. -/
example : (∀ t, 2 ≤ t → (fun t : ℕ => if t = 0 then 0 else 2) t = 2) ∧
    (∀ t, t < 2 → (fun t : ℕ => if t = 0 then 0 else 2) t =
      if costA t ≤ 1 / 2 * costA ((fun t : ℕ => if t = 0 then 0 else 2) (t + 1)) then t
      else (fun t : ℕ => if t = 0 then 0 else 2) (t + 1)) ∧
    commitmentValue (1 / 2) costA 2 0 = 1 / 2 ∧
    1 / 4 + weightedCost (1 / 2) costA 1 < weightedCost (1 / 2) costA 0 ∧ costA 0 < costA 1 := by
  have hmin := (naive_min_eq_and_not_lt (β := 1 / 2) (κ := 0) (c := costA) (n := 2) (m := 1)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (fun s hs1 hs2 => by
      interval_cases s <;> norm_num [costA])).1
  refine ⟨fun t ht => by simp; omega, fun t ht => ?_, ?_, ?_, ?_⟩
  · interval_cases t <;> norm_num [costA]
  · rw [commitmentValue, ← hmin]
    norm_num [weightedCost, costA]
  · norm_num [weightedCost, costA]
  · norm_num [costA]

/-- With costs $10, 3, 4$ and $\beta = 1/2$, the days $2, 2, 2$ satisfy the backward-induction
equations, the value of commitment of day $2$ is $1/2$, and fixing day $1$ at the price $1/4$ is
strictly preferred and lowers the cost from $4$ to $3$. -/
example : (∀ t, 2 ≤ t → (fun _ : ℕ => 2) t = 2) ∧
    (∀ t, t < 2 → (fun _ : ℕ => 2) t =
      if costB t ≤ 1 / 2 * costB ((fun _ : ℕ => 2) (t + 1)) then t else (fun _ : ℕ => 2) (t + 1)) ∧
    commitmentValue (1 / 2) costB 2 2 = 1 / 2 ∧
    1 / 4 + weightedCost (1 / 2) costB 1 < weightedCost (1 / 2) costB 2 ∧ costB 1 < costB 2 := by
  have hmin := (naive_min_eq_and_not_lt (β := 1 / 2) (κ := 0) (c := costB) (n := 2) (m := 1)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (fun s hs1 hs2 => by
      interval_cases s <;> norm_num [costB])).1
  have hlt : 1 / 4 + weightedCost (1 / 2) costB 1 < weightedCost (1 / 2) costB 2 := by
    norm_num [weightedCost, costB]
  refine ⟨fun t _ => rfl, fun t ht => ?_, ?_, hlt, ?_⟩
  · interval_cases t <;> norm_num [costB]
  · rw [commitmentValue, ← hmin]
    norm_num [weightedCost, costB]
  · exact (cost_lt_of_lt (n := 2) (by norm_num) (by norm_num)
      (fun t _ => by unfold costB; split_ifs <;> norm_num) (by norm_num) le_rfl hlt).1 (by norm_num)

end DomainsTest.Economics.IntertemporalChoice.CommitmentDevice
