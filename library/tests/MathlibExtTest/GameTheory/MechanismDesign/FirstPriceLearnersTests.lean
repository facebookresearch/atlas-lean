/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FirstPriceLearners
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Tests for learners in the first-price auction

* The bid $1/2$ earns $1/2$ against the bid $1/4$, $1/4$ against the bid $1/2$, and nothing
  against the bid $3/4$.
* With the change of variables $p = 1 - b$, the payoff is the profit $p$ times the chance of a
  seller at price $p$ against a rival price $q$, with split ties.
* The random bid of density $1/(1 - x)$ on $[0, 1 - 1/e]$ earns $1 - 1/e$ against the bid $0$.
* The revenue $1 - 2/e$ lies between $0.26$ and $0.27$; the extremal law reaches it, and every
  coarse correlated equilibrium with nonnegative integrable bids raises more than $0.26$.
* Equal bids $1$ form a pure Nash equilibrium, and equal bids $1/2$ do not.
* In rounds without positive regret and with nonnegative bids, the average revenue is more than
  $0.26$.

The example on coarse correlated equilibria assumes a probability law, the no-deviation inequalities
and nonnegative integrable bids, and the example on rounds assumes $T \ge 1$, nonnegative bids and
regrets at most $0$; every other hypothesis is proved.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.FirstPriceLearners

namespace MathlibExtTest.GameTheory.MechanismDesign.FirstPriceLearners

-- A win, a tie and a loss with the bid 1/2.
example : payoff (1 / 2) (1 / 4) = 1 / 2 ∧ payoff (1 / 2) (1 / 2) = 1 / 4 ∧
    payoff (1 / 2) (3 / 4) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [payoff]

-- The profit of a seller at price `p` against the price `q`, with split ties.
private noncomputable def profit (p q : ℝ) : ℝ :=
  p * (if p < q then 1 else if p = q then 1 / 2 else 0)

-- With bids `1 - p` and `1 - q`, the payoff is the profit.
example (p q : ℝ) : payoff (1 - p) (1 - q) = profit p q := by
  unfold payoff profit
  have h1 : (1 - q < 1 - p) ↔ p < q := by constructor <;> intro h <;> linarith
  have h2 : (1 - p = 1 - q) ↔ p = q := by constructor <;> intro h <;> linarith
  simp only [h1, h2, sub_sub_cancel]

-- The random bid against the bid 0.
example : ∫ x in (0 : ℝ)..(1 - Real.exp (-1)), payoff x 0 / (1 - x) = 1 - Real.exp (-1) := by
  rw [integral_payoff_div_one_sub.2 0 le_rfl, sub_zero, max_eq_left]
  linarith [Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)]

-- The value of `1 - 2/e`.
private theorem revenue_bounds : 0.26 < 1 - 2 * Real.exp (-1) ∧ 1 - 2 * Real.exp (-1) < 0.27 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have he : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, one_div]
  rw [he]
  constructor
  · rw [lt_sub_iff_add_lt, mul_one_div, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith)]
    nlinarith
  · rw [sub_lt_iff_lt_add, mul_one_div, ← sub_lt_iff_lt_add', lt_div_iff₀ (by linarith)]
    nlinarith

-- The extremal law raises `1 - 2/e`, between 0.26 and 0.27.
example : 0.26 < ∫ b, max (b false) (b true) ∂((volume.restrict (Ioc (0 : ℝ) 1)).map
      (fun v (_ : Bool) => max 0 (1 - Real.exp (-1) / v))) ∧
    ∫ b, max (b false) (b true) ∂((volume.restrict (Ioc (0 : ℝ) 1)).map
      (fun v (_ : Bool) => max 0 (1 - Real.exp (-1) / v))) < 0.27 := by
  rw [(extremal_law rfl).2.2.2.2]
  exact revenue_bounds

-- Every coarse correlated equilibrium with nonnegative integrable bids raises more than 0.26.
example {μ : Measure (Bool → ℝ)} [IsProbabilityMeasure μ] (hnn : ∀ᵐ b ∂μ, ∀ j, 0 ≤ b j)
    (hint : ∀ j, Integrable (fun b : Bool → ℝ => b j) μ)
    (hcce : ∀ j (x : ℝ), ∫ b, payoff x (b (!j)) ∂μ ≤ ∫ b, payoff (b j) (b (!j)) ∂μ) :
    0.26 < ∫ b, max (b false) (b true) ∂μ := by
  have h := le_integral_max (ε := 0) hnn hint fun j x => by rw [add_zero]; exact hcce j x
  linarith [revenue_bounds.1]

-- Equal bids 1 form a pure Nash equilibrium; equal bids 1/2 do not.
example : MathlibExt.GameTheory.DominantStrategy.IsNash (fun j b => payoff (b j) (b (!j)))
      (fun _ => (1 : ℝ)) ∧
    ¬ MathlibExt.GameTheory.DominantStrategy.IsNash (fun j b => payoff (b j) (b (!j)))
      (fun _ => (1 / 2 : ℝ)) := by
  refine ⟨(isNash_iff _).2 rfl, fun h => ?_⟩
  have := congrFun ((isNash_iff _).1 h) true
  norm_num at this

-- Rounds without positive regret and with nonnegative bids raise more than 0.26 on average.
example {T : ℕ} [NeZero T] {play : Fin T → Bool → ℝ} (hnn : ∀ t j, 0 ≤ play t j)
    (hreg : ∀ j (x : ℝ), ∑ t, payoff x (play t (!j)) - ∑ t, payoff (play t j) (play t (!j)) ≤ 0) :
    0.26 < (∑ t, max (play t false) (play t true)) / T := by
  have h := le_average_max (ε := 0) hnn fun j x => by rw [mul_zero]; exact hreg j x
  linarith [revenue_bounds.1]

end MathlibExtTest.GameTheory.MechanismDesign.FirstPriceLearners
