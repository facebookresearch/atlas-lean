/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BilateralTrade.UniformPostedPrice
import Mathlib.Tactic.NormNum

/-! # Tests for posted prices between a seller and a buyer with uniform cost and value

For a seller and a buyer with cost and value independent and uniform on $[0, 1]$ who report them
truthfully:

* the price $1/3$ keeps the expected gains from trade $1/9$ and trades with probability $2/9$;
* the price $1/2$ keeps $1/8$, three quarters of the $1/6$ of the mechanism that trades exactly when
  the reported value is at least the reported cost;
* the price $2$ keeps less than $1/8$ and never trades on $[0, 1]^2$.

The examples assume no hypothesis; every hypothesis of the theorems is proved. -/

namespace MathlibExtTest.GameTheory.MechanismDesign.BilateralTrade.UniformPostedPrice

open _root_.MathlibExt.GameTheory.MechanismDesign.BilateralTrade
open _root_.MathlibExt.GameTheory.MechanismDesign.BilateralTrade.UniformPostedPrice

-- The mechanism that trades exactly when the reported value is at least the reported cost.
private noncomputable def tradeWhenWorth : BilateralMechanism where
  alloc s b := if s ≤ b then 1 else 0
  payBuyer _ _ := 0
  paySeller _ _ := 0
  alloc_mem s b := by by_cases h : s ≤ b <;> simp [h]

-- The mechanism `tradeWhenWorth` is efficient.
private lemma efficient_tradeWhenWorth : Efficient tradeWhenWorth := fun s _ b _ =>
  ⟨fun h => by simp [tradeWhenWorth, h.le], fun h => by simp [tradeWhenWorth, not_le.2 h]⟩

/-- The price $1/3$ keeps the expected gains from trade $1/9$ and trades with probability $2/9$. -/
example : gains (postedPrice (1 / 3)) = 1 / 9 ∧ tradeProb (postedPrice (1 / 3)) = 2 / 9 := by
  rw [gains_postedPrice (by norm_num) (by norm_num),
    tradeProb_postedPrice (by norm_num) (by norm_num)]
  norm_num

/-- The price $1/2$ keeps $1/8$, three quarters of the $1/6$ of the mechanism that trades exactly
when the reported value is at least the reported cost. -/
example : gains (postedPrice (1 / 2)) = 1 / 8 ∧ gains tradeWhenWorth = 1 / 6 ∧
    gains (postedPrice (1 / 2)) = 3 / 4 * gains tradeWhenWorth := by
  have h1 : gains (postedPrice (1 / 2)) = 1 / 8 := (gains_postedPrice_le (1 / 2)).2.2 rfl
  have h2 := gains_of_efficient efficient_tradeWhenWorth
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- The price $2$ keeps less than $1/8$ and never trades on $[0, 1]^2$. -/
example : gains (postedPrice 2) < 1 / 8 ∧
    ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, (postedPrice 2).alloc c v = 0 := by
  refine ⟨lt_of_le_of_ne (gains_postedPrice_le 2).1 fun h => ?_, fun c _ v hv => ?_⟩
  · have := (gains_postedPrice_le 2).2.1 h
    norm_num at this
  · have : ¬ (c ≤ 2 ∧ 2 ≤ v) := fun h => by linarith [hv.2, h.2]
    simp [postedPrice, this]

end MathlibExtTest.GameTheory.MechanismDesign.BilateralTrade.UniformPostedPrice
