/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.DollarAuction
import Mathlib.Tactic

/-!
# Tests for backward induction in the dollar auction

* A prize of 1 dollar, budgets of 2.50 dollars and steps of 5 cents: $s = 20$, $b = 50$. Here $s$ is
  an integer; some backward-induction profile, which is subgame perfect, ends with the payoffs
  $(20 - 12, 0)$, those of a first bid of 12 steps (60 cents).
* A prize $s = 9/2$, which is not an integer, and budgets $b = 10$: every backward-induction profile
  ends with the payoffs $(9/2 - 2, 0)$, those of a first bid of $2$.

The second example takes any backward-induction profile; every other hypothesis is proved.
-/

namespace MathlibExtTest.GameTheory.DollarAuction

open MathlibExt.GameTheory MathlibExt.GameTheory.DollarAuction PerfectInfoGame Profile

-- The margin of the prize 20 is 19.
private theorem margin_twenty : margin 20 = 19 := by
  unfold margin
  rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

-- The margin of the prize 9/2 is 4.
private theorem margin_nine_halves : margin (9 / 2) = 4 := by
  unfold margin
  rw [show ⌈(9 / 2 : ℝ)⌉₊ = 5 from Nat.ceil_eq_iff (by norm_num) |>.2 ⟨by norm_num, by norm_num⟩]

-- Prize 20, budgets 50: some backward-induction profile ends with (20 - 12, 0).
example : ∃ τ : Profile (dollarAuction 20 50), IsBackwardInduction τ ∧ IsSubgamePerfect τ ∧
    τ.outcome = fun i => if i = 0 then 20 - 12 else 0 := by
  have h := (dollarAuction_outcome (s := 20) (by norm_num) (b := 50) (by norm_num)).2
  rw [margin_twenty] at h
  simpa using h

-- Prize 9/2, budgets 10: every backward-induction profile ends with (9/2 - 2, 0).
example (τ : Profile (dollarAuction (9 / 2) 10)) (hτ : IsBackwardInduction τ) :
    τ.outcome = fun i => if i = 0 then 9 / 2 - 2 else 0 := by
  have hint : ∀ n : ℕ, (n : ℝ) ≠ 9 / 2 := by
    intro n hn
    have : ((2 * n : ℕ) : ℝ) = ((9 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective this
    omega
  have h := (dollarAuction_outcome (s := 9 / 2) (by norm_num) (b := 10) (by norm_num)).1 hint τ hτ
  rw [margin_nine_halves] at h
  simpa using h

end MathlibExtTest.GameTheory.DollarAuction
