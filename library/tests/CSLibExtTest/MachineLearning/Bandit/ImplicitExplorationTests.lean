/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Bandit.ImplicitExploration
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Tests for implicit-exploration loss estimates

One round and two arms. The policy plays arm `0` with probability `1/4` and arm `1` with
probability `3/4`, `γ = 1/4`, and the losses are `1` for arm `0` and `1/2` for arm `1`.

* The estimates are `2` and `0` when arm `0` is played, and `0` and `1/2` when arm `1` is
  played: the rare arm is overestimated when it is played.
* With the coefficients `2γ = 1/2` on both arms, the weighted deviation is `1/4` or `-1/2`, and
  its exponential moment is `e^{1/4}/4 + 3 e^{-1/2}/4`, below the bound `1`.
* The tail and the bound for all arms apply, here and for an adaptive policy over three rounds.
-/

open Cslib.MachineLearning.Bandit.Adversarial

namespace CSLibExtTest.MachineLearning.Bandit.ImplicitExploration

private noncomputable def coin : PMF (Fin 2) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (if i = 0 then 1 / 4 else 3 / 4)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private theorem coin_toReal (i : Fin 2) : (coin i).toReal = if i = 0 then 1 / 4 else 3 / 4 := by
  rw [coin, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

private noncomputable def pol : Policy 2 := fun _ _ ↦ coin

private noncomputable def loss : Fin 1 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 1 / 2

private theorem loss_mem (t : Fin 1) (i : Fin 2) : 0 ≤ loss t i ∧ loss t i ≤ 1 := by
  unfold loss
  split_ifs <;> norm_num

-- When arm `0` is played, the estimates are `2` for arm `0` and `0` for arm `1`.
example : ixEstimate pol (1 / 4) loss (fun _ ↦ 0) 0 0 = 2 ∧
    ixEstimate pol (1 / 4) loss (fun _ ↦ 0) 0 1 = 0 := by
  simp only [ixEstimate, pol, coin_toReal, loss]
  norm_num

-- When arm `1` is played, the estimates are `0` for arm `0` and `1/2` for arm `1`.
example : ixEstimate pol (1 / 4) loss (fun _ ↦ 1) 0 0 = 0 ∧
    ixEstimate pol (1 / 4) loss (fun _ ↦ 1) 0 1 = 1 / 2 := by
  simp only [ixEstimate, pol, coin_toReal, loss]
  norm_num

-- The coefficients `2γ = 1/2` on both arms.
private noncomputable def half : (t : ℕ) → (Fin t → Fin 2 × ℝ) → Fin 2 → ℝ := fun _ _ _ ↦ 1 / 2

private theorem half_mem : ∀ t h i, 0 ≤ half t h i ∧ half t h i ≤ 2 * (1 / 4 : ℝ) :=
  fun _ _ _ ↦ by norm_num [half]

-- The exponential moment of the weighted deviation is `e^{1/4}/4 + 3 e^{-1/2}/4`, at most `1`.
example : (actionLaw pol loss).expect (fun a ↦ Real.exp (∑ t : Fin 1, ∑ i,
      half t (Fin.take t t.isLt.le (history loss a)) i * (ixEstimate pol (1 / 4) loss a t i -
        loss t i))) = 1 / 4 * Real.exp (1 / 4) + 3 / 4 * Real.exp (-1 / 2) ∧
    1 / 4 * Real.exp (1 / 4) + 3 / 4 * Real.exp (-1 / 2) ≤ 1 := by
  have hb := (expect_exp_le_one_and_toOuterMeasure_le pol (γ := 1 / 4) (by norm_num) loss
    loss_mem half half_mem).1
  have hval : (actionLaw pol loss).expect (fun a ↦ Real.exp (∑ t : Fin 1, ∑ i,
      half t (Fin.take t t.isLt.le (history loss a)) i * (ixEstimate pol (1 / 4) loss a t i -
        loss t i))) = 1 / 4 * Real.exp (1 / 4) + 3 / 4 * Real.exp (-1 / 2) := by
    rw [expect_actionLaw_succ, actionLaw_zero, PMF.expect_eq_sum, Fintype.sum_unique,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul, PMF.expect_eq_sum]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, ixEstimate, pol, coin_toReal, half, loss,
      Fin.snoc, Fin.val_zero, lt_self_iff_false, dite_false, cast_eq]
    norm_num
  exact ⟨hval, hval ▸ hb⟩

-- The tail: the weighted deviation is at least `log 2` with probability at most `1/2`.
example : (actionLaw pol loss).toOuterMeasure {a | Real.log (1 / (1 / 2)) ≤ ∑ t : Fin 1, ∑ i,
      half t (Fin.take t t.isLt.le (history loss a)) i * (ixEstimate pol (1 / 4) loss a t i -
        loss t i)} ≤ ENNReal.ofReal (1 / 2) :=
  (expect_exp_le_one_and_toOuterMeasure_le pol (γ := 1 / 4) (by norm_num) loss loss_mem half
    half_mem).2 _ (by norm_num)

-- The bound for all arms at once.
example (δ : ℝ) (hδ : 0 < δ) : (actionLaw pol loss).toOuterMeasure
    {a | ∃ i, Real.log ((2 : ℕ) / δ) / (2 * (1 / 4)) ≤
      ∑ t, (ixEstimate pol (1 / 4) loss a t i - loss t i)} ≤ ENNReal.ofReal δ :=
  toOuterMeasure_exists_le_sum_ixEstimate_sub_le pol (by norm_num) loss loss_mem hδ

-- An adaptive policy over three rounds: after a round, keep the arm played if its loss was at
-- most `1/2`, and switch otherwise.
private noncomputable def follow : Policy 2 := fun t h ↦
  if ht : 0 < t then
    PMF.pure (if (h ⟨t - 1, by omega⟩).2 ≤ 1 / 2 then (h ⟨t - 1, by omega⟩).1
      else 1 - (h ⟨t - 1, by omega⟩).1)
  else coin

private noncomputable def loss3 : Fin 3 → Fin 2 → ℝ := fun t i ↦ if (t : ℕ) = i then 1 else 0

example (δ : ℝ) (hδ : 0 < δ) : (actionLaw follow loss3).toOuterMeasure
    {a | ∃ i, Real.log ((2 : ℕ) / δ) / (2 * (1 / 8)) ≤
      ∑ t, (ixEstimate follow (1 / 8) loss3 a t i - loss3 t i)} ≤ ENNReal.ofReal δ :=
  toOuterMeasure_exists_le_sum_ixEstimate_sub_le follow (by norm_num) loss3
    (fun t i ↦ by unfold loss3; split_ifs <;> norm_num) hδ

end CSLibExtTest.MachineLearning.Bandit.ImplicitExploration
