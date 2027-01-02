/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ReputationBound
import Mathlib.Tactic

/-! Examples for the reputation bound in the product-choice game.

A firm chooses high (true) or low (false) quality, a short-run customer buys (true) or not
(false). The firm earns $2$ for high quality and a purchase, $0$ for high quality and no
purchase, $3$ for low quality and a purchase and $1$ for low quality and no purchase; the
customer earns $3$, $2$, $0$ and $1$ in the same cases. The firm is the commitment type, choosing
high quality in every period, with prior probability $1/10$; the threshold is $1/2$ and the discount
factor $9/10$. The example on one customer assumes a law of quality that gives high quality a
probability above $1/2$ and a best response to it, and the payoff example assumes that every
customer best-responds to its prediction; every other hypothesis of the theorems used is proved:

* for every behavior of the normal type, every play of the customers and every horizon, at most
  $\lfloor \ln(1/10) / \ln(1/2) \rfloor = 3$ periods have a predicted probability of high quality of
  at most $1/2$, and one behavior of the normal type gives exactly $3$ such periods for every play
  of the customers and every horizon of at least $3$ periods;
* a customer who expects high quality with probability above $1/2$ and best-responds buys;
* for every behavior of the normal type and every play of customers who best-respond to their
  predictions, the normalized discounted payoff of choosing high quality in every period is at least
  $(9/10)^3 \cdot 2 = 729/500$;
* in the stage game low quality pays the firm strictly more than high quality whatever the customer
  does, the customer's best response to low quality is not to buy, and this outcome pays the firm
  $1 < 729/500$. -/

namespace MathlibExtTest.GameTheory.ReputationBound

open Finset MathlibExt.GameTheory.ReputationBound MathlibExt.DiscountedSum

noncomputable section

/-- The firm's payoff: quality first, purchase second. -/
def firmPayoff : Bool → Bool → ℝ
  | true, true => 2
  | true, false => 0
  | false, true => 3
  | false, false => 1

/-- The customer's payoff: quality first, purchase second. -/
def customerPayoff : Bool → Bool → ℝ
  | true, true => 3
  | true, false => 2
  | false, true => 0
  | false, false => 1

/-- The bound $\lfloor \ln \mu / \ln \bar\pi \rfloor$ on the number of doubting periods is $3$ for
the prior $1/10$ and the threshold $1/2$. -/
theorem floor_log_eq_three : ⌊Real.log (1 / 10) / Real.log (1 / 2)⌋₊ = 3 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hl1 : Real.log 8 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
  have hl2 : Real.log 10 < Real.log 16 := Real.log_lt_log (by norm_num) (by norm_num)
  have hr : Real.log (1 / 10) / Real.log (1 / 2) = Real.log 10 / Real.log 2 := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv, neg_div_neg_eq]
  rw [hr, Nat.floor_eq_iff (div_nonneg (Real.log_nonneg (by norm_num)) h2.le),
    le_div_iff₀ h2, div_lt_iff₀ h2]
  push_cast
  constructor <;> linarith

/-- For every behavior of the normal type, every play of the customers and every horizon, at most
$3$ periods have a predicted probability of high quality of at most $1/2$. -/
example (σ : List (Bool × Bool) → PMF Bool) (b : ℕ → Bool) (T : ℕ) :
    #{t ∈ range T | commitProb (1 / 10) σ true b t ≤ 1 / 2} ≤ 3 := by
  have h := card_filter_commitProb_le (μ := 1 / 10) (π := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) σ true b T
  rwa [floor_log_eq_three] at h

/-- One behavior of the normal type gives exactly $3$ such periods, for every play of the customers
and every horizon of at least $3$ periods. -/
example : ∃ σ : List (Bool × Bool) → PMF Bool, ∀ (b : ℕ → Bool) (T : ℕ), 3 ≤ T →
    #{t ∈ range T | commitProb (1 / 10) σ true b t ≤ 1 / 2} = 3 := by
  have h := exists_card_filter_commitProb_eq (A₂ := Bool) (μ := 1 / 10) (π := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (a := true) (a' := false)
    (by decide)
  rw [floor_log_eq_three] at h
  exact h

/-- A customer who expects high quality with probability above $1/2$ and best-responds buys,
which gives the firm $2$. That $q$ is nonnegative belongs to the hypothesis on laws in the bound on
the payoff; it is not used here. -/
theorem le_firmPayoff (q : Bool → ℝ) (_hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (hq : 1 / 2 < q true) (y : Bool)
    (hy : ∀ y', ∑ x, q x * customerPayoff x y' ≤ ∑ x, q x * customerPayoff x y) :
    2 ≤ firmPayoff true y := by
  rw [Fintype.sum_bool] at hq1
  cases y
  · have h := hy true
    simp only [Fintype.sum_bool, customerPayoff] at h
    linarith
  · simp [firmPayoff]

/-- Choosing high quality in every period earns at least $729/500$ against customers who
best-respond to their predictions, whatever the behavior of the normal type. -/
theorem payoff_ge (σ : List (Bool × Bool) → PMF Bool) (b : ℕ → Bool)
    (hbr : ∀ t y', ∑ x, prediction (1 / 10) σ true b t x * customerPayoff x y' ≤
      ∑ x, prediction (1 / 10) σ true b t x * customerPayoff x (b t)) :
    729 / 500 ≤ (1 - 9 / 10) * discountedValue (9 / 10) (fun t => firmPayoff true (b t)) := by
  have h := le_discountedValue (μ := 1 / 10) (π := 1 / 2) (δ := 9 / 10) (m := 0) (v := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    firmPayoff customerPayoff true (fun y => by cases y <;> simp [firmPayoff])
    le_firmPayoff σ b hbr
  rw [floor_log_eq_three] at h
  norm_num at h ⊢
  linarith

/-- In the stage game low quality pays the firm strictly more than high quality whatever the
customer does, the customer's best response to low quality is not to buy, and this outcome pays the
firm $1$, less than $729/500$. -/
example : (∀ y, firmPayoff true y < firmPayoff false y) ∧
    (∀ y, customerPayoff false y ≤ customerPayoff false false) ∧
    firmPayoff false false = 1 ∧ firmPayoff false false < 729 / 500 := by
  refine ⟨fun y => ?_, fun y => ?_, rfl, ?_⟩
  · cases y <;> norm_num [firmPayoff]
  · cases y <;> norm_num [customerPayoff]
  · norm_num [firmPayoff]

end

end MathlibExtTest.GameTheory.ReputationBound
