/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.VerifiableRewards.UnfinishedAnswers

/-!
# Answers that do not finish and the policy gradient: examples

* Every answer finishes (`f = 1`): the mean update over the finished answers is the gradient
  `π(y)(r(y) - S)` of the mean reward, for every baseline.
* One answer: both mean updates are `0`.
* For `Z > 0`, an answer that never finishes: its coordinate of the mean update over the finished
  answers is `-(A - b) π(y)`.
* Two answers with `f = (1, 1/20)`, `r = (1/2, 1)` at the uniform policy: `A = 11/21`,
  `S = 11/40`, `∇A = (-10/441, 10/441)` and `∇S = (9/80, -9/80)`.
* For `Z > 0`, the same reward `1` for every answer: `A = 1` and `∇A = 0`, but `∇S = ∇Z`.
-/

namespace CSLibExtTest.UnfinishedAnswers

open Cslib.MachineLearning.VerifiableRewards Finset Real

-- Every answer finishes: the mean update over the finished answers is `π(y)(r(y) - S)`, for every
-- baseline.
example {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y] (z r : Y → ℝ) (b : ℝ) (y : Y) :
    finishedUpdate z 1 r b y = softmax z y * (r y - zeroCountedReward z 1 r) := by
  have hZ : finishProb z 1 = 1 := by
    simp [finishProb, dotProduct, sum_softmax]
  have h := ((finishedUpdate_eq z 1 r (by rw [hZ]; norm_num) b).2.1) y
  rw [h, hZ]
  simp

-- One answer: both mean updates are `0`.
example (z f r : Fin 1 → ℝ) (hf : 0 < f 0) (b : ℝ) :
    keptUpdate z f r b 0 = 0 ∧ finishedUpdate z f r b 0 = 0 := by
  have hs : softmax z 0 = 1 := by
    have := sum_softmax z
    simpa using this
  have hZ : finishProb z f = f 0 := by simp [finishProb, dotProduct, hs]
  have hS : zeroCountedReward z f r = f 0 * r 0 := by
    simp [zeroCountedReward, dotProduct, hs]
  refine ⟨?_, ?_⟩
  · rw [keptUpdate_eq, hS, hs]; ring
  · rw [((finishedUpdate_eq z f r (by rw [hZ]; exact hf) b).2.1) 0, hZ, hS, hs]
    field_simp
    ring

-- For `Z > 0`, an answer that never finishes: its coordinate is `-(A - b) π(y)`.
example {Y : Type*} [Fintype Y] [DecidableEq Y] [Nonempty Y] (z f r : Y → ℝ)
    (hZ : 0 < finishProb z f) (b : ℝ) (y : Y) (hy : f y = 0) :
    finishedUpdate z f r b y = -((finishedMean z f r - b) * softmax z y) := by
  rw [((finishedUpdate_eq z f r hZ b).1) y, hy]
  ring

-- Two answers with `f = (1, 1/20)` and `r = (1/2, 1)` at the uniform policy.
example :
    finishedMean 0 ![1, 1 / 20] ![1 / 2, 1] = 11 / 21 ∧
    zeroCountedReward 0 ![1, 1 / 20] ![1 / 2, 1] = 11 / 40 ∧
    (∀ y, softmax 0 y * ![1, 1 / 20] y *
        (![1 / 2, 1] y - finishedMean 0 ![1, 1 / 20] ![1 / 2, 1]) /
        finishProb 0 ![1, 1 / 20] = ![-10 / 441, 10 / 441] y) ∧
    ∀ y, softmax 0 y * (![1, 1 / 20] y * ![1 / 2, 1] y -
        zeroCountedReward 0 ![1, 1 / 20] ![1 / 2, 1]) = ![9 / 80, -9 / 80] y := by
  have hs : ∀ y, softmax (0 : Fin 2 → ℝ) y = 1 / 2 := by
    intro y
    simp [softmax]
  have hZ : finishProb 0 ![1, 1 / 20] = 21 / 40 := by
    simp only [finishProb, dotProduct, Fin.sum_univ_two, hs]
    norm_num
  have hS : zeroCountedReward 0 ![1, 1 / 20] ![1 / 2, 1] = 11 / 40 := by
    simp only [zeroCountedReward, dotProduct, Fin.sum_univ_two, hs, Pi.mul_apply]
    norm_num
  have hA : finishedMean 0 ![1, 1 / 20] ![1 / 2, 1] = 11 / 21 := by
    rw [finishedMean, hS, hZ]; norm_num
  refine ⟨hA, hS, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [hA, hZ, hs]
    fin_cases y <;> norm_num
  · rw [hS, hs]
    fin_cases y <;> norm_num

-- For `Z > 0`, the same reward `1` for every answer: `A = 1` and `∇A = 0`, but `∇S = ∇Z`.
example {Y : Type*} [Fintype Y] [Nonempty Y] (z f : Y → ℝ) (hZ : 0 < finishProb z f) :
    finishedMean z f 1 = 1 ∧
    (∀ y, softmax z y * f y * ((1 : Y → ℝ) y - finishedMean z f 1) / finishProb z f = 0) ∧
    ∀ y, softmax z y * (f y * (1 : Y → ℝ) y - zeroCountedReward z f 1) =
      softmax z y * (f y - finishProb z f) := by
  have hSZ : zeroCountedReward z f 1 = finishProb z f := by
    simp [zeroCountedReward, finishProb]
  have hA : finishedMean z f 1 = 1 := by
    rw [finishedMean, hSZ, div_self hZ.ne']
  refine ⟨hA, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [hA]; simp
  · rw [hSZ]; simp

end CSLibExtTest.UnfinishedAnswers
