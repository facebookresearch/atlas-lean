/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.HalfOnTheBestArm
import Mathlib.Tactic.NormNum

/-!
# Tests for half of the pulls on the best arm

* A share of one half moved to one half changes nothing.
* A Bernoulli instance with two arms: one half on the best arm costs at most a factor two.
* Two Gaussian arms of unit variance with the gap `Δ`, for every real `Δ`: one half is a best share.
* Five Gaussian arms of unit variance with equal gaps `Δ`, for every real `Δ`: one third is a best
  share, and the coefficient of the best rate is `10/9` times the one at one half.
-/

open Finset
open scoped ENNReal
open Cslib.MachineLearning.Bandit
open Cslib.MachineLearning.Bandit.HalfOnTheBestArm

namespace CSLibExtTest.MachineLearning.Bandit.HalfOnTheBestArm

/-! ### Nothing changes at the same share -/

-- Moving the share of the best arm from one half to one half keeps every proportion.
example {α : Type} [Fintype α] [DecidableEq α] (w : PMF α) (b : α) (hb : w b = 2⁻¹) (a : α) :
    withShare w b (by rw [hb]; exact ENNReal.inv_lt_one.2 ENNReal.one_lt_two) 2⁻¹
      (ENNReal.inv_le_one.2 one_le_two) a = w a := by
  by_cases ha : a = b
  · subst ha
    rw [(min_mul_rate_le_rate_withShare (fun (_ : Unit) _ ↦ 0) w a _ _).1, hb]
  · simp [withShare, ha, hb, ENNReal.div_self, ENNReal.one_sub_inv_two]

/-! ### Two Bernoulli arms -/

-- With two Bernoulli arms, the best rate with one half on the best arm gives at most twice the
-- characteristic time.
example (μ : BernoulliIdentificationInstance 2) :
    (⨆ (w : PMF (Fin 2)) (_ : w μ.best = 2⁻¹), μ.allocationRate w)⁻¹ ≤
      2 * μ.characteristicTime :=
  (allocationRate_half_on_best le_rfl μ).2

/-! ### Two Gaussian arms with equal gaps -/

-- With two arms, for every real `Δ`, one half is a share of the best arm with the largest rate.
example (Δ β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    let g : ℝ → ℝ := fun β ↦ β * (1 - β) / (1 + ((2 : ℕ) - 2) * β) * Δ ^ 2 / 2
    g β ≤ g (1 / 2) := by
  intro g
  have h := (equalGapRate_best_share (K := 2) le_rfl 0 Δ).2.2.1 β hβ0 hβ1
  have hs : Real.sqrt (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
  simp only [hs] at h
  norm_num [g] at h ⊢
  linarith

/-! ### Five Gaussian arms with equal gaps -/

-- With five arms, for every real `Δ`, one third is a share of the best arm with the largest rate,
-- and the factor `2 * 5 / (1 + √4) ^ 2` between this rate and the one at one half is `10/9`; for
-- `Δ > 0` it is the ratio of the two rates.
example (Δ β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    let g : ℝ → ℝ := fun β ↦ β * (1 - β) / (1 + ((5 : ℕ) - 2) * β) * Δ ^ 2 / 2
    g β ≤ g (1 / 3) ∧ 2 * (5 : ℕ) / (1 + Real.sqrt ((5 : ℕ) - 1)) ^ 2 = (10 / 9 : ℝ) := by
  intro g
  have h := (equalGapRate_best_share (K := 5) (by norm_num) 0 Δ).2.2.1 β hβ0 hβ1
  have hs : Real.sqrt (((5 : ℕ) : ℝ) - 1) = 2 := by
    rw [show (((5 : ℕ) : ℝ) - 1) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [hs] at h
  refine ⟨?_, equal_gaps_ratio.2.1⟩
  norm_num [g] at h ⊢
  linarith

end CSLibExtTest.MachineLearning.Bandit.HalfOnTheBestArm
