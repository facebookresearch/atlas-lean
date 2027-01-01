/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.AdaptiveSampleMeanBias
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tests for the bias of the sample mean of an adaptively played arm

Fair coins: two independent rewards, each equal to `1` or `0` with probability `1/2`, and a second
play exactly when the first reward is `1`. Every hypothesis of the theorems is proved.

* The sample mean has mean `3/8`, below the mean `1/2` of the rewards.
* The number of plays is nondecreasing in each reward, so the sample mean is at most `1/2` in
  expectation.
* Wald's identity `E[N M] = E N / 2`, the mean number of plays `3/2`, and the covariance
  `Cov(M, N) = 3/16` of the sample mean and the number of plays.
-/

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit.AdaptiveSampleMeanBias
open scoped unitInterval

namespace CSLibExtTest.MachineLearning.Bandit.AdaptiveSampleMeanBias

-- The probability `1/2`.
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem coe_half : (half : ℝ) = 1 / 2 := rfl

-- The law of the two rewards and of the other information (none).
private noncomputable abbrev P : Measure (Unit × (Fin 2 → ℝ)) :=
  (Measure.dirac ()).prod (Measure.pi fun _ : Fin 2 ↦ bernoulliMeasure (1 : ℝ) 0 half)

-- Each reward is integrable with mean `1/2`.
private theorem hint (_t : Fin 2) : Integrable id (bernoulliMeasure (1 : ℝ) 0 half) :=
  integrable_bernoulliMeasure 1 0 half id

private theorem hmean (_t : Fin 2) : ∫ a, a ∂bernoulliMeasure (1 : ℝ) 0 half = 1 / 2 := by
  rw [integral_bernoulliMeasure, coe_half]
  norm_num

-- The number of plays is measurable, between `1` and `2`, and a stopping rule.
private theorem hNm : Measurable secondIfOne :=
  Measurable.ite (measurableSet_le measurable_const
    ((measurable_pi_apply 0).comp measurable_snd)) measurable_const measurable_const

private theorem hN1 (z : Unit × (Fin 2 → ℝ)) : 1 ≤ secondIfOne z := by
  unfold secondIfOne; split_ifs <;> norm_num

private theorem hNn (z : Unit × (Fin 2 → ℝ)) : secondIfOne z ≤ 2 := by
  unfold secondIfOne; split_ifs <;> norm_num

private theorem hstop (w : Unit) (x y : Fin 2 → ℝ) (t : ℕ)
    (h : ∀ s : Fin 2, (s : ℕ) < t → x s = y s) :
    t < secondIfOne (w, x) ↔ t < secondIfOne (w, y) := by
  simp only [secondIfOne]
  rcases Nat.lt_or_ge t 1 with ht | ht
  · constructor <;> intro _ <;> split_ifs <;> omega
  · simp only [h 0 (by simp; omega)]

-- A better reward never leads to fewer plays.
private theorem hmono (w : Unit) (x : Fin 2 → ℝ) (t : Fin 2) :
    Monotone fun a ↦ secondIfOne (w, Function.update x t a) := by
  intro a b hab
  fin_cases t
  · simp only [secondIfOne, Fin.zero_eta, Function.update_self]
    split_ifs <;> first | omega | (exfalso; linarith)
  · simp only [secondIfOne, Fin.mk_one, ne_eq, zero_ne_one, not_false_eq_true,
      Function.update_of_ne]
    exact le_rfl

-- The sample mean has mean `3/8`.
example : ∫ z, sampleMean secondIfOne z ∂P = 3 / 8 := by
  rw [integral_sampleMean_bernoulli, coe_half]
  norm_num

-- The sample mean is at most the mean `1/2` of the rewards in expectation.
example : ∫ z, sampleMean secondIfOne z ∂P ≤ 1 / 2 :=
  (integral_sampleMean_sign hint hmean hNm hN1 hNn hstop).1 hmono

-- The mean number of plays is `3/2`.
private theorem integral_N : ∫ z, (secondIfOne z : ℝ) ∂P = 3 / 2 := by
  have hm : Measurable fun z : Unit × (Fin 2 → ℝ) ↦ (secondIfOne z : ℝ) :=
    (measurable_from_nat (f := fun k : ℕ ↦ (k : ℝ))).comp hNm
  rw [P, Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable
    hm.aestronglyMeasurable]
  have e : ∀ x : Fin 2 → ℝ, (secondIfOne ((), x) : ℝ) =
      (fun q : ℝ × ℝ ↦ if 1 ≤ q.1 then (2 : ℝ) else 1) (MeasurableEquiv.finTwoArrow x) := by
    intro x
    by_cases hx : 1 ≤ x 0 <;> simp [secondIfOne, MeasurableEquiv.finTwoArrow_apply, hx]
  simp only [e]
  rw [(measurePreserving_finTwoArrow (bernoulliMeasure (1 : ℝ) 0 half)).integral_comp'
    (fun q : ℝ × ℝ ↦ if 1 ≤ q.1 then (2 : ℝ) else 1), integral_prod]
  · simp only [integral_bernoulliMeasure, coe_half, smul_eq_mul]
    norm_num
  · refine (integrable_const (2 : ℝ)).mono' (Measurable.ite (measurableSet_le measurable_const
      measurable_fst) measurable_const measurable_const).aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
    split_ifs <;> norm_num

-- Wald's identity: `E[N M] = E N / 2`.
example : ∫ z, (secondIfOne z : ℝ) * sampleMean secondIfOne z ∂P =
    1 / 2 * ∫ z, (secondIfOne z : ℝ) ∂P :=
  (integral_sampleMean_sub hint hmean hNm hN1 hNn hstop).1

-- The covariance of the sample mean and the number of plays is `3/16`.
example : cov[sampleMean secondIfOne, fun z ↦ (secondIfOne z : ℝ); P] = 3 / 16 := by
  have h := (integral_sampleMean_sub (ρ := Measure.dirac ())
    (ν := fun _ : Fin 2 ↦ bernoulliMeasure (1 : ℝ) 0 half) hint hmean hNm hN1 hNn hstop).2.1
  rw [integral_sampleMean_bernoulli, coe_half, integral_N] at h
  linarith

end CSLibExtTest.MachineLearning.Bandit.AdaptiveSampleMeanBias
