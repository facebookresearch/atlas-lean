/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.LeaveOneOutBaseline
import Mathlib.Tactic

/-!
# Tests for the leave-one-out baseline

* With two responses the leave-one-out direction is
  `(1/2) ((r₁ - r₂) ∇ log π(y₁) + (r₂ - r₁) ∇ log π(y₂))`, twice the group-relative direction.
* Equal rewards give the zero direction.
* With one response the identity with the group-relative direction fails: that direction is `0`,
  while the leave-one-out direction, whose baseline is an empty average, is `r₁ ∇ log π(y₁)`.
* With two independent draws the group-relative direction has mean `(1/2) ∇J`.
-/

open Cslib.MachineLearning Cslib.MachineLearning.LeaveOneOutBaseline
open Cslib.MachineLearning.GroupRelativeReinforce Finset
open scoped Gradient

namespace CSLibExtTest.MachineLearning.VerifiableRewards.LeaveOneOutBaseline

variable {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem erase_zero_two : (univ : Finset (Fin 2)).erase 0 = {1} := by decide

private theorem erase_one_two : (univ : Finset (Fin 2)).erase 1 = {0} := by decide

-- Two responses: the leave-one-out baseline of each response is the other reward.
example (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X) (y : Fin 2 → Y) (θₜ : E) :
    leaveOneOutDirection π r x y θₜ = (1 / 2 : ℝ) •
      ((r x (y 0) - r x (y 1)) • ∇ (fun θ => Real.log (π θ x (y 0))) θₜ +
        (r x (y 1) - r x (y 0)) • ∇ (fun θ => Real.log (π θ x (y 1))) θₜ) := by
  simp only [leaveOneOutDirection, Fin.sum_univ_two, erase_zero_two, erase_one_two,
    sum_singleton]
  norm_num

-- Two responses: the leave-one-out direction is twice the group-relative direction.
example (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X) (y : Fin 2 → Y) (θₜ : E) :
    leaveOneOutDirection π r x y θₜ = (2 : ℝ) • direction π r x y θₜ := by
  rw [leaveOneOutDirection_eq_smul_direction π r x y θₜ le_rfl]
  norm_num

-- Equal rewards give the zero direction.
example {K : ℕ} (hK : 2 ≤ K) (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X) (y : Fin K → Y)
    (θₜ : E) (c : ℝ) (hr : ∀ i, r x (y i) = c) :
    leaveOneOutDirection π r x y θₜ = 0 := by
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (K : ℝ) - 1 ≠ 0 := by linarith
  have hcoef : ∀ i : Fin K, r x (y i) - 1 / ((K : ℝ) - 1) * ∑ j ∈ univ.erase i, r x (y j) = 0 := by
    intro i
    simp only [hr, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Nat.cast_sub (by omega)]
    field_simp
    ring
  unfold leaveOneOutDirection
  rw [sum_eq_zero fun i _ => by rw [hcoef i, zero_smul], smul_zero]

-- One response: the group-relative direction is `0`, and the leave-one-out direction is not
-- `K / (K - 1)` times it: its baseline is an empty average, so it is `r₁ ∇ log π(y₁)`.
example (π : E → X → Y → ℝ) (r : X → Y → ℝ) (x : X) (y : Fin 1 → Y) (θₜ : E) :
    direction π r x y θₜ = 0 ∧
      leaveOneOutDirection π r x y θₜ =
        r x (y 0) • ∇ (fun θ => Real.log (π θ x (y 0))) θₜ := by
  refine ⟨by simp [direction], ?_⟩
  simp [leaveOneOutDirection]

-- Two independent draws: the group-relative direction has mean `(1/2) ∇J`.
example [Fintype Y] (p : E → X → PMF Y) (r : X → Y → ℝ) (x : X) (θₜ : E)
    (hpos : ∀ y, 0 < p θₜ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ => (p θ x y).toReal) θₜ) :
    ∑ y : Fin 2 → Y, (∏ i, (p θₜ x (y i)).toReal) •
        direction (fun θ x y => (p θ x y).toReal) r x y θₜ =
      (1 / 2 : ℝ) • ∇ (fun θ => ∑ y, (p θ x y).toReal * r x y) θₜ := by
  rw [(expectation_leaveOneOutDirection p r x θₜ le_rfl hpos hdiff).2]
  norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.LeaveOneOutBaseline
