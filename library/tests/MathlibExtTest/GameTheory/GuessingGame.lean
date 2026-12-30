/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.GuessingGame
import Mathlib.Tactic

/-! # Tests for the guessing game

The examples take three players and the factor $p = 2/3$: every player choosing $0$ is a Nash
equilibrium, by the uniqueness every player choosing $50$ is not one, and against two players who
choose $50$ the number $200/7$ wins the whole prize. With ten players and $p = 2/3$ the factor is
$9/14$, the number $450/14$ wins against nine players who choose $50$, and the levels
$50 (9/14)^k$ tend to $0$. A last example takes two players with the numbers $10$ and $60$. Every
hypothesis is proved. -/

open MathlibExt.GameTheory MathlibExt.GameTheory.GuessingGame

namespace MathlibExtTest.GameTheory.GuessingGame

/-- With three players and $p = 2/3$, every player choosing $0$ is a Nash equilibrium. -/
example : (guessingGame 3 (2 / 3)).IsNash fun _ => ⟨0, by norm_num⟩ :=
  isNash_zero (by norm_num) (by norm_num)

/-- With three players and $p = 2/3$, every player choosing $50$ is not a Nash equilibrium. -/
example : ¬ (guessingGame 3 (2 / 3)).IsNash fun _ => ⟨50, by norm_num⟩ := by
  intro h
  have := eq_zero_of_isNash (by norm_num) (by norm_num) (by norm_num) h 0
  norm_num at this

/-- With three players and $p = 2/3$, against two players who choose $50$ the number
$200/7 = (4/7) \cdot 50$ wins the whole prize. -/
example : (guessingGame 3 (2 / 3)).payoff 0 ![⟨200 / 7, by norm_num⟩, ⟨50, by norm_num⟩,
    ⟨50, by norm_num⟩] = 1 := by
  refine (payoff_eq_one_of_others_eq (by norm_num) (by norm_num) _ 0 (y := 50) (by norm_num)
    (fun j hj => ?_) ?_).2
  · fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl
  · norm_num

/-- With ten players and $p = 2/3$ the factor is $r = 9/14$, and against nine players who choose
$50$ the first level of reasoning, $450/14 \approx 32.1$, wins the whole prize. -/
example : (2 / 3 : ℝ) * ((10 : ℕ) - 1) / ((10 : ℕ) - 2 / 3) = 9 / 14 ∧
    (guessingGame 10 (2 / 3)).payoff 0 (fun l => if l = 0 then ⟨450 / 14, by norm_num⟩
      else ⟨50, by norm_num⟩) = 1 := by
  refine ⟨by norm_num, (payoff_eq_one_of_others_eq (by norm_num) (by norm_num) _ 0 (y := 50)
    (by norm_num) (fun j hj => ?_) ?_).2⟩
  · simp [hj]
  · norm_num

/-- With ten players and $p = 2/3$ the levels $50 (9/14)^k$ tend to $0$. -/
example : Filter.Tendsto (fun k : ℕ => 50 * ((2 / 3 : ℝ) * ((10 : ℕ) - 1) / ((10 : ℕ) - 2 / 3)) ^ k)
    Filter.atTop (nhds 0) :=
  (levels (by norm_num) (by norm_num) (by norm_num)).2

/-- With two players and $p = 2/3$, the numbers $10$ and $60$: the first player wins the prize. -/
example : (guessingGame 2 (2 / 3)).payoff 0 ![⟨10, by norm_num⟩, ⟨60, by norm_num⟩] = 1 :=
  (payoff_two (by norm_num) _ (by norm_num)).1

end MathlibExtTest.GameTheory.GuessingGame
