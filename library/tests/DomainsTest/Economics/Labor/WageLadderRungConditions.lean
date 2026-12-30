/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Labor.WageLadderRungConditions

/-!
# Tests for the rung conditions of the wage ladder

* With a single rung, the conditions give the value of unemployment.
* With two rungs, the lower wage is read off the top rung, the sum having one term.
-/

open Finset WantedExt.Economics.UrnBallHiringEmploymentWanted Domains.Economics.Labor.WageLadder

namespace DomainsTest.Economics.Labor.WageLadderRungConditions

-- A single rung: the value of unemployment.
example {r σ lam₁ lam₀ C S y b Ju : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hlam₁ : 0 < lam₁)
    (hσlam : σ + lam₁ ≤ 1) (hlam₀ : lam₀ ∈ Set.Ioo 0 1) (hC : 0 < C) (hS : 0 < S)
    {w a J : ℕ → ℝ} :
    let U := (urnBallHiringEmployment C S hC hS).1
    let Q : ℕ → ℝ := fun i => if i ≤ 1 then U.applicantHireProb (a i) else 0
    (∀ i, 1 ≤ i → i ≤ 1 → 0 < a i) →
    (∀ i, 1 ≤ i → i ≤ 1 → C / U.hireProb (a i) = (y - w i) / (r + σ + lam₁ * Q (i + 1))) →
    (∀ i, 1 ≤ i → i < 1 → J i = (w i + σ * Ju - lam₁ * S + lam₁ * Q (i + 1) * J (i + 1)) /
      (r + σ + lam₁ * Q (i + 1))) →
    J 1 = (w 1 + σ * Ju) / (r + σ) →
    J 0 = Ju →
    (∀ i, 1 ≤ i → i ≤ 1 → J i - J (i - 1) = C / U.offerValue (a i)) →
    r * Ju = b - lam₀ * S + lam₀ * Q 1 * (J 1 - Ju) →
    Ju = (b - lam₀ * S + lam₀ * C * (Q 1 / U.offerValue (a 1))) / r := by
  intro U Q ha hfree hval hJM hJ0 hrung hu
  exact (ladder_eq_of_rungConditions le_rfl hr hσ hlam₁ hσlam hlam₀ hC hS ha hfree hval hJM hJ0
    hrung hu).2.2

-- Two rungs: the lower wage from the top rung.
example {r σ lam₁ lam₀ C S y b Ju : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hlam₁ : 0 < lam₁)
    (hσlam : σ + lam₁ ≤ 1) (hlam₀ : lam₀ ∈ Set.Ioo 0 1) (hC : 0 < C) (hS : 0 < S)
    {w a J : ℕ → ℝ} :
    let U := (urnBallHiringEmployment C S hC hS).1
    let Q : ℕ → ℝ := fun i => if i ≤ 2 then U.applicantHireProb (a i) else 0
    (∀ i, 1 ≤ i → i ≤ 2 → 0 < a i) →
    (∀ i, 1 ≤ i → i ≤ 2 → C / U.hireProb (a i) = (y - w i) / (r + σ + lam₁ * Q (i + 1))) →
    (∀ i, 1 ≤ i → i < 2 → J i = (w i + σ * Ju - lam₁ * S + lam₁ * Q (i + 1) * J (i + 1)) /
      (r + σ + lam₁ * Q (i + 1))) →
    J 2 = (w 2 + σ * Ju) / (r + σ) →
    J 0 = Ju →
    (∀ i, 1 ≤ i → i ≤ 2 → J i - J (i - 1) = C / U.offerValue (a i)) →
    r * Ju = b - lam₀ * S + lam₀ * Q 1 * (J 1 - Ju) →
    w 1 = w 2 + lam₁ * S - lam₁ * U.applicantHireProb (a 2) * C / U.offerValue (a 2) -
      (r + σ) * C / U.offerValue (a 2) := by
  intro U Q ha hfree hval hJM hJ0 hrung hu
  have h := (ladder_eq_of_rungConditions (M := 2) (by norm_num) hr hσ hlam₁ hσlam hlam₀ hC hS
    ha hfree hval hJM hJ0 hrung hu).2.1 0 le_rfl
  simp only [Nat.sub_zero, zero_add, range_one, sum_singleton, show 2 - 1 = 1 from rfl] at h
  rw [h.1]
  simp only [show (2 : ℕ) ≤ 2 from le_rfl, ite_true]
  ring

end DomainsTest.Economics.Labor.WageLadderRungConditions
