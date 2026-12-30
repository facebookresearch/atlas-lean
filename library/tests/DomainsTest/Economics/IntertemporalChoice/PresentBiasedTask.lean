/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.IntertemporalChoice.PresentBiasedTask
import Mathlib.Tactic

/-! # Tests for a present-biased agent with one task

The examples take the costs $3, 5, 8, 13$ on days $0$ to $3$: with weight $\beta = 1/2$ on later
costs the naive agent does the task on day $3$ and pays $13$, the sophisticated agent on day $1$
and pays $5$, and with $\beta = 1$ both do it on day $0$ and pay $3$. A last example treats a task
with a single day. Every hypothesis is proved. -/

open Domains.Economics.IntertemporalChoice.PresentBiasedTask

namespace DomainsTest.Economics.IntertemporalChoice.PresentBiasedTask

-- The costs 3, 5, 8, 13 on days 0, 1, 2, 3, and 13 on every later day.
private noncomputable def cost (t : ℕ) : ℝ :=
  if t = 0 then 3 else if t = 1 then 5 else if t = 2 then 8 else 13

/-- With $\beta = 1/2$ the naive agent waits until the last day $3$ and pays $13$: on days $0$, $1$
and $2$ the cost is more than half the cost of the next day. -/
example : naiveDate (1 / 2) cost 3 = 3 ∧ cost (naiveDate (1 / 2) cost 3) = 13 := by
  have h : naiveDate (1 / 2) cost 3 = 3 := by
    have mem := Nat.sInf_mem (s := {t | t = 3 ∨ ∀ s, t < s → s ≤ 3 → cost t ≤ 1 / 2 * cost s})
      ⟨3, Or.inl rfl⟩
    have le : naiveDate (1 / 2) cost 3 ≤ 3 := Nat.sInf_le (Or.inl rfl)
    change naiveDate (1 / 2) cost 3 = 3 ∨ ∀ s, naiveDate (1 / 2) cost 3 < s → s ≤ 3 →
      cost (naiveDate (1 / 2) cost 3) ≤ 1 / 2 * cost s at mem
    interval_cases hν : naiveDate (1 / 2) cost 3
    · rcases mem with h | h
      · norm_num at h
      · have := h 1 (by norm_num) (by norm_num)
        norm_num [cost] at this
    · rcases mem with h | h
      · norm_num at h
      · have := h 2 (by norm_num) (by norm_num)
        norm_num [cost] at this
    · rcases mem with h | h
      · norm_num at h
      · have := h 3 (by norm_num) (by norm_num)
        norm_num [cost] at this
    · rfl
  refine ⟨h, ?_⟩
  rw [h]
  norm_num [cost]

/-- With $\beta = 1/2$ the sophisticated agent does the task on day $1$ and pays $5$: its self of
day $2$ would wait until day $3$, and $5 \le 13/2$ while $3 > 5/2$. -/
example : sophDate (1 / 2) cost 3 0 = 1 ∧ cost (sophDate (1 / 2) cost 3 0) = 5 := by
  have h3 : sophDate (1 / 2) cost 3 3 = 3 := by
    rw [sophDate]
    norm_num
  have h2 : sophDate (1 / 2) cost 3 2 = 3 := by
    rw [sophDate]
    norm_num [h3, cost]
  have h1 : sophDate (1 / 2) cost 3 1 = 1 := by
    rw [sophDate]
    norm_num [h2, cost]
  have h0 : sophDate (1 / 2) cost 3 0 = 1 := by
    rw [sophDate]
    norm_num [h1, cost]
  refine ⟨h0, ?_⟩
  rw [h0]
  norm_num [cost]

/-- With $\beta = 1$ both agents do the task on day $0$, the cheapest day, of cost $3$. -/
example : naiveDate 1 cost 3 = 0 ∧ sophDate 1 cost 3 0 = 0 := by
  refine naiveDate_one_eq_and_sophDate_one_eq (by norm_num) (fun s _ => ?_) (fun s hs => ?_)
  · norm_num only [cost, ite_true]
    split_ifs <;> norm_num
  · omega

/-- A task with a single day is done on that day by both agents, whatever $\beta$ and the cost. -/
example (β : ℝ) (c : ℕ → ℝ) : naiveDate β c 0 = 0 ∧ sophDate β c 0 0 = 0 := by
  refine ⟨Nat.le_zero.1 (Nat.sInf_le (Or.inl rfl)), ?_⟩
  rw [sophDate]
  simp

end DomainsTest.Economics.IntertemporalChoice.PresentBiasedTask
