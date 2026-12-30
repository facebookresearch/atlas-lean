/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BestResponseShare
import Mathlib.Tactic

/-! # Tests for a share of best responders in two-action population games

The examples take Hawk–Dove with the threshold $x^* = 1/2$: with half of the population revising,
the band is $[1/4, 3/4]$ and one period takes $1/4$ to $5/8$; a start at $0$ reaches $1/2$ in one
period and stays there, which is the case that the theorem on the absence of a limit excludes;
with half of the population revising, the start $1/3$ goes to $2/3$ and back in every period, so
its path never meets $1/2$ and has no limit; with everybody revising, the start $3/10$ goes to $1$,
then $0$, then $1$. In a coordination game with the same threshold and half of the population
revising, the start $2/5$ goes to $0$. Every hypothesis is proved. -/

open Filter Topology MathlibExt.GameTheory.BestResponseShare

namespace MathlibExtTest.GameTheory.BestResponseShare

/-- With $x^* = 1/2$ and $\alpha = 1/2$, one period takes the share $1/4$, the lower end of the band
$[1/4, 3/4]$, to $5/8$, which is in the band. -/
example : anticoordinationStep (1 / 2) (1 / 2) (1 / 4) = 5 / 8 ∧
    anticoordinationStep (1 / 2) (1 / 2) (1 / 4) ∈
      Set.Icc ((1 - 1 / 2) * (1 / 2)) (1 / 2 + 1 / 2 * (1 - 1 / 2)) := by
  refine ⟨by norm_num [anticoordinationStep], ?_⟩
  exact anticoordinationStep_mem_band (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- With $x^* = 1/2$ and $\alpha = 1/2$, the start $0$ reaches $1/2$ in one period and stays there:
its path reaches $x^*$, so the theorem on the absence of a limit does not apply to it. -/
example (t : ℕ) : (anticoordinationStep (1 / 2) (1 / 2))^[t + 1] 0 = 1 / 2 := by
  induction t with
  | zero => norm_num [anticoordinationStep]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    norm_num [anticoordinationStep]

/-- With $x^* = 1/2$ and $\alpha = 1/2$, the start $1/3$ goes to $2/3$ and back in every period: its
path never meets $x^*$ and has no limit. -/
example : (∀ t, (anticoordinationStep (1 / 2) (1 / 2))^[t] (1 / 3) = 1 / 3 ∨
      (anticoordinationStep (1 / 2) (1 / 2))^[t] (1 / 3) = 2 / 3) ∧
    ∀ L, ¬ Tendsto (fun t => (anticoordinationStep (1 / 2) (1 / 2))^[t] (1 / 3)) atTop (𝓝 L) := by
  have h1 : anticoordinationStep (1 / 2) (1 / 2) (1 / 3) = 2 / 3 := by
    norm_num [anticoordinationStep]
  have h2 : anticoordinationStep (1 / 2) (1 / 2) (2 / 3) = 1 / 3 := by
    norm_num [anticoordinationStep]
  have hp : ∀ t, (anticoordinationStep (1 / 2) (1 / 2))^[t] (1 / 3) = 1 / 3 ∨
      (anticoordinationStep (1 / 2) (1 / 2))^[t] (1 / 3) = 2 / 3 := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inr (by rw [h, h1])
      · exact Or.inl (by rw [h, h2])
  refine ⟨hp, (not_tendsto_of_ne (by norm_num) (by norm_num) (by norm_num) fun t => ?_).2⟩
  rcases hp t with h | h <;> rw [h] <;> norm_num

/-- With $x^* = 1/2$ and everybody revising, the start $3/10$ goes to $1$, then to $0$, then to
$1$. -/
example : (anticoordinationStep 1 (1 / 2))^[1] (3 / 10) = 1 ∧
    (anticoordinationStep 1 (1 / 2))^[2] (3 / 10) = 0 ∧
    (anticoordinationStep 1 (1 / 2))^[3] (3 / 10) = 1 := by
  have h1 : (anticoordinationStep 1 (1 / 2))^[1] (3 / 10) = 1 := by
    norm_num [anticoordinationStep]
  have hs := anticoordinationStep_one_iterate (xs := 1 / 2) (by norm_num) (by norm_num)
    (x₀ := 3 / 10) (by norm_num)
  have h2 : (anticoordinationStep 1 (1 / 2))^[2] (3 / 10) = 0 := by
    rw [(hs 1 le_rfl).2, h1]; norm_num
  refine ⟨h1, h2, ?_⟩
  rw [(hs 2 (by norm_num)).2, h2]; norm_num

/-- In a coordination game with $x^* = 1/2$ and $\alpha = 1/2$, the start $2/5$ goes to $0$. -/
example : Tendsto (fun t => (coordinationStep (1 / 2) (1 / 2))^[t] (2 / 5)) atTop (𝓝 0) :=
  ((coordinationStep_iterate (by norm_num) (by norm_num) (by norm_num)).1 (by norm_num)).2

end MathlibExtTest.GameTheory.BestResponseShare
