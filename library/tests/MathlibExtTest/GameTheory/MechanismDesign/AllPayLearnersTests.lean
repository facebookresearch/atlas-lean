/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AllPayLearners
import Mathlib.Tactic

/-!
# Tests for learners in the all-pay auction

* The higher bid wins and both bidders pay; at equal bids bidder $0$ wins.
* With $\varepsilon = 0$, every coarse correlated equilibrium with nonnegative integrable bids has
  mean total payment exactly $1$, and the bids $V$ and $1 - V$, for $V$ uniform on $(0, 1]$, form
  one.
* With $\varepsilon = 1/32$, every coarse correlated $\varepsilon$-equilibrium with nonnegative
  integrable bids has mean total payment at least $9/16$, and the bids $\max(0, V - 1/4)$ and
  $\max(0, 3/4 - V)$ form one with mean total payment $9/16$.
* In the two rounds $(1/4, 3/4)$ and $(3/4, 1/4)$ some bidder has positive regret.

The two examples on an arbitrary coarse correlated equilibrium assume a probability law of
nonnegative integrable bids with the equilibrium property, and the two examples on an explicit law
take $\mu$ equal to it; every other hypothesis is proved.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign MathlibExt.GameTheory.MechanismDesign.AllPayLearners
open QuasilinearMechanism

namespace MathlibExtTest.GameTheory.MechanismDesign.AllPayLearners

-- The higher bid wins and both bidders pay; at equal bids bidder 0 wins.
example : (allPay 2).utility 0 1 ![1 / 2, 1 / 4] = 1 / 2 ∧
    (allPay 2).utility 1 1 ![1 / 2, 1 / 4] = -1 / 4 ∧
    (allPay 2).utility 0 1 ![1 / 2, 1 / 2] = 1 / 2 ∧
    (allPay 2).utility 1 1 ![1 / 2, 1 / 2] = -1 / 2 := by
  simp only [allPay_utility_eq, SingleItemPricing.vickreyWinner_finTwo]
  norm_num

-- With ε = 0 every coarse correlated equilibrium of nonnegative integrable bids pays exactly 1.
example {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ] (hnn : ∀ᵐ b ∂μ, ∀ m, 0 ≤ b m)
    (hint : ∀ m, Integrable (fun b : Fin 2 → ℝ => b m) μ)
    (hcce : ∀ m (x : ℝ), 0 ≤ x → ∫ b, (allPay 2).utility m 1 (Function.update b m x) ∂μ ≤
      ∫ b, (allPay 2).utility m 1 b ∂μ) :
    ∫ b, (b 0 + b 1) ∂μ = 1 := by
  have h := le_integral_add_and_le hnn hint (ε := 0) fun m x hx => by
    rw [add_zero]; exact hcce m x hx
  exact le_antisymm (by simpa using h.2) (by simpa using h.1 le_rfl (by norm_num))

-- The bids V and 1 - V form a coarse correlated equilibrium with ε = 0.
example {μ : Measure (Fin 2 → ℝ)}
    (hμ : μ = (volume.restrict (Ioc (0 : ℝ) 1)).map (fun v => ![v, 1 - v])) :
    ∀ m (x : ℝ), 0 ≤ x → ∫ b, (allPay 2).utility m 1 (Function.update b m x) ∂μ ≤
      ∫ b, (allPay 2).utility m 1 b ∂μ := by
  obtain ⟨-, -, h, -⟩ := upper_law (μ := μ) (ε := 0) le_rfl (by rw [hμ]; simp)
  intro m x hx
  simpa using h m x hx

-- With ε = 1/32 every coarse correlated ε-equilibrium pays at least 9/16.
example {μ : Measure (Fin 2 → ℝ)} [IsProbabilityMeasure μ] (hnn : ∀ᵐ b ∂μ, ∀ m, 0 ≤ b m)
    (hint : ∀ m, Integrable (fun b : Fin 2 → ℝ => b m) μ)
    (hcce : ∀ m (x : ℝ), 0 ≤ x → ∫ b, (allPay 2).utility m 1 (Function.update b m x) ∂μ ≤
      ∫ b, (allPay 2).utility m 1 b ∂μ + 1 / 32) :
    9 / 16 ≤ ∫ b, (b 0 + b 1) ∂μ := by
  have hs : √(2 * (1 / 32 : ℝ)) = 1 / 4 := by
    rw [show 2 * (1 / 32 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := (le_integral_add_and_le hnn hint hcce).1 (by norm_num) (by norm_num)
  rw [hs] at h
  linarith

-- With ε = 1/32 the bids max(0, V - 1/4) and max(0, 3/4 - V) reach 9/16.
example {μ : Measure (Fin 2 → ℝ)}
    (hμ : μ = (volume.restrict (Ioc (0 : ℝ) 1)).map
      (fun v => ![max 0 (v - 1 / 4), max 0 (1 - v - 1 / 4)])) :
    (∀ m (x : ℝ), 0 ≤ x → ∫ b, (allPay 2).utility m 1 (Function.update b m x) ∂μ ≤
      ∫ b, (allPay 2).utility m 1 b ∂μ + 1 / 32) ∧ ∫ b, (b 0 + b 1) ∂μ = 9 / 16 := by
  have hs : √(2 * (1 / 32 : ℝ)) = 1 / 4 := by
    rw [show 2 * (1 / 32 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨-, -, hcce, hS⟩ := lower_law (μ := μ) (ε := 1 / 32) (by norm_num) (by norm_num)
    (by rw [hμ, hs])
  refine ⟨hcce, ?_⟩
  rw [hS, hs]
  norm_num

-- In the two rounds (1/4, 3/4) and (3/4, 1/4) some bidder has positive regret.
example : ∃ m, ∃ x : ℝ, 0 ≤ x ∧
    0 < ∑ t, (allPay 2).utility m 1 (Function.update (![![1 / 4, 3 / 4], ![3 / 4, 1 / 4]] t) m x) -
      ∑ t, (allPay 2).utility m 1 (![![1 / 4, 3 / 4], ![3 / 4, 1 / 4]] t) :=
  exists_regret_pos _ fun t m => by fin_cases t <;> fin_cases m <;> norm_num

end MathlibExtTest.GameTheory.MechanismDesign.AllPayLearners
