/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ExponentiatedGradientPortfolio
import Mathlib.Tactic

/-! # Tests for the exponentiated gradient against constant rebalanced portfolios

* One round with the price relatives $(1, 1/2)$: from $(1/2, 1/2)$ the log wealth is
  $\log(3/4)$, and against every constant rebalanced portfolio the loss is at most
  $\log 2 + 1/2$ at the rate $1$ with $r = 1/2$.
* The alternating market over two rounds: halves have log wealth $\log(9/32)$ and each asset
  $\log(1/4)$; over $2m$ rounds the exponentiated gradient with the tuned rate exceeds each asset by
  at least $m \log(9/8) - 4 \sqrt{m \log 2}$.

Every hypothesis of the theorems is proved for these examples. -/

namespace CSLibExtTest.MachineLearning.ExponentiatedGradientPortfolio

open Real Cslib.MachineLearning.ExponentiatedGradientPortfolio

/-- One round from halves on the price relatives $(1, 1/2)$ gives the log wealth $\log(3/4)$. -/
example (η : ℝ) : logWealth η [![1, 1 / 2]] (fun _ => 1 / 2) = log (3 / 4) := by
  simp only [logWealth, Fin.sum_univ_two]
  norm_num

/-- With $r = 1/2$ and the rate $1$, one round loses at most $\log 2 + 1/2$ to every constant
rebalanced portfolio. -/
example {u : Fin 2 → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∑ i, u i = 1) :
    crpLogWealth u [![1, 1 / 2]] - logWealth 1 [![1, 1 / 2]] (fun _ => 1 / 2) ≤ log 2 + 1 / 2 := by
  have h := crpLogWealth_sub_logWealth_le (n := 2) (η := 1) (r := 1 / 2) one_pos (by norm_num)
    [![1, 1 / 2]] (fun x hx i => by
      simp only [List.mem_singleton] at hx
      subst hx
      fin_cases i <;> norm_num) hu0 hu1
  norm_num at h ⊢
  linarith

/-- Over two rounds of the alternating market, halves have log wealth $\log(9/32)$ and each asset
$\log(1/4)$. -/
example : crpLogWealth ![1 / 2, 1 / 2] (alternating 1) = log (9 / 32) ∧
    ∀ i, crpLogWealth (Pi.single i 1) (alternating 1) = log (1 / 4) := by
  have h := crpLogWealth_alternating 1
  simpa using h

/-- Over $2m$ rounds of the alternating market, the exponentiated gradient with the tuned rate
exceeds each asset by at least $m \log(9/8) - 4 \sqrt{m \log 2}$. -/
example {m : ℕ} (hm : 0 < m) :
    m * log (1 / 4) + (m * log (9 / 8) - 4 * √(m * log 2)) ≤
      logWealth (√(log 2 / m) / 2) (alternating m) (fun _ => 1 / 2) :=
  le_logWealth_alternating hm

end CSLibExtTest.MachineLearning.ExponentiatedGradientPortfolio
