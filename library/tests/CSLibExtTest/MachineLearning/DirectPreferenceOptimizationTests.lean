/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.DirectPreferenceOptimization
import Mathlib.Tactic

/-!
# Tests for the direct preference optimization loss

* The three losses are the Bradley–Terry and Plackett–Luce losses of the implicit reward written
  out.
* A policy has implicit reward $0$ against itself, for every $\beta$; its loss is $\log 2$ on every
  dataset of $N \ge 1$ comparisons and on every dataset of $N \ge 1$ rankings of two responses.
* At a response that the policy does not charge, the implicit reward is $0$.
* With one prompt, the uniform reference on two responses and the policy $(2/3, 1/3)$, the loss of
  the comparison of the first response over the second is $\log(1 + 2^{-\beta})$.

The first, fourth and fifth examples take a dataset of $N \ge 1$ entries, and the sixth a response
that the policy does not charge; every other hypothesis is proved.
-/

namespace CSLibExtTest.DirectPreferenceOptimization

open Real (log exp sigmoid log_zero log_one log_inv log_div sigmoid_def rpow_def_of_pos
  sigmoid_zero)
open Finset Cslib.MachineLearning
open scoped BigOperators

variable {X Y : Type*}

/-- The loss on a dataset of comparisons is minus the mean logarithm of the logistic function of the
differences of implicit rewards. -/
example {N : ℕ} [NeZero N] (β : ℝ) (π πref : X → PMF Y) (D : Fin N → X × Y × Y) :
    dpoLoss β π πref D = -𝔼 i, log (sigmoid
      (β * log ((π (D i).1 (D i).2.1).toReal / (πref (D i).1 (D i).2.1).toReal) -
        β * log ((π (D i).1 (D i).2.2).toReal / (πref (D i).1 (D i).2.2).toReal))) :=
  rfl

/-- The population loss is the weighted sum over prompts and pairs of responses. -/
example [Fintype X] [Fintype Y] (ρ : PMF X) (μ : X → PMF Y) (p : X → Y → Y → ℝ) (β : ℝ)
    (π πref : X → PMF Y) :
    dpoPopulationLoss ρ μ p β π πref = -∑ x, (ρ x).toReal * ∑ y, ∑ y', (μ x y).toReal *
      (μ x y').toReal * (p x y y' * log (sigmoid (β * log ((π x y).toReal / (πref x y).toReal) -
        β * log ((π x y').toReal / (πref x y').toReal)))) :=
  rfl

/-- The loss on a dataset of rankings is minus the mean logarithm of the Plackett–Luce probabilities
with the implicit rewards. -/
example {N K : ℕ} (β : ℝ) (π πref : X → PMF Y)
    (D : Fin N → X × (Fin K → Y) × Equiv.Perm (Fin K)) :
    dpoPlackettLuceLoss β π πref D = -𝔼 i, log (∏ k,
      exp (β * log ((π (D i).1 ((D i).2.1 ((D i).2.2 k))).toReal /
        (πref (D i).1 ((D i).2.1 ((D i).2.2 k))).toReal)) /
        ∑ j ∈ Ici k, exp (β * log ((π (D i).1 ((D i).2.1 ((D i).2.2 j))).toReal /
          (πref (D i).1 ((D i).2.1 ((D i).2.2 j))).toReal))) :=
  rfl

-- The implicit reward of a policy against itself is zero.
private theorem implicitReward_self (β : ℝ) (π : X → PMF Y) (p : X × Y) :
    implicitReward β π π p = 0 := by
  simp only [implicitReward]
  rcases eq_or_ne (π p.1 p.2).toReal 0 with h | h
  · rw [h, div_zero, log_zero, mul_zero]
  · rw [div_self h, log_one, mul_zero]

/-- A policy measured against itself has loss $\log 2$ on every dataset of $N \ge 1$ comparisons,
for every $\beta$. -/
example {N : ℕ} [NeZero N] (β : ℝ) (π : X → PMF Y) (D : Fin N → X × Y × Y) :
    dpoLoss β π π D = log 2 := by
  simp only [dpoLoss, bradleyTerryLoss, implicitReward_self, sub_self, sigmoid_zero]
  rw [Finset.expect_const univ_nonempty, log_inv]
  ring

/-- A policy measured against itself has loss $\log 2$ on every dataset of $N \ge 1$ rankings of two
responses, for every $\beta$. -/
example {N : ℕ} (β : ℝ) (π : X → PMF Y) (D : Fin N → X × (Fin 2 → Y) × Equiv.Perm (Fin 2))
    [NeZero N] : dpoPlackettLuceLoss β π π D = log 2 := by
  simp only [dpoPlackettLuceLoss, plackettLuce_two, bradleyTerry_eq_sigmoid, implicitReward_self,
    sub_self, sigmoid_zero]
  rw [Finset.expect_const univ_nonempty, log_inv]
  ring

/-- At a response that the policy does not charge, the implicit reward is $0$. -/
example (β : ℝ) (π πref : X → PMF Y) (x : X) (y : Y) (h : π x y = 0) :
    implicitReward β π πref (x, y) = 0 := by
  simp [implicitReward, h]

-- The uniform reference on two responses.
private noncomputable def unif : Unit → PMF (Fin 2) := fun _ =>
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

-- The policy that gives the probabilities 2/3 and 1/3 to the two responses.
private noncomputable def pol : Unit → PMF (Fin 2) := fun _ =>
  PMF.ofFintype (fun i => ENNReal.ofReal (if i = 0 then 2 / 3 else 1 / 3)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

/-- With one prompt, the uniform reference on two responses and the policy $(2/3, 1/3)$, the
comparison of the first response over the second has loss $\log(1 + 2^{-\beta})$. -/
example (β : ℝ) :
    dpoLoss β pol unif (![((), 0, 1)] : Fin 1 → Unit × Fin 2 × Fin 2) =
      log (1 + (2 : ℝ) ^ (-β)) := by
  have h0 : (pol () 0).toReal = 2 / 3 := by
    simp only [pol, PMF.ofFintype_apply, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by norm_num)]
  have h1 : (pol () 1).toReal = 1 / 3 := by
    simp only [pol, PMF.ofFintype_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by norm_num)]
  have hu : ∀ i, (unif () i).toReal = 1 / 2 := by
    intro i
    simp [unif]
  have hd : β * log (2 / 3 / (1 / 2)) - β * log (1 / 3 / (1 / 2)) = β * log 2 := by
    rw [← mul_sub, ← log_div (by norm_num) (by norm_num)]
    norm_num
  simp only [dpoLoss, bradleyTerryLoss, implicitReward, Fintype.expect_eq_sum_div_card,
    Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, div_one, Matrix.cons_val_zero]
  rw [h0, h1, hu, hu, hd, sigmoid_def, log_inv, neg_neg, rpow_def_of_pos (by norm_num)]
  ring_nf

end CSLibExtTest.DirectPreferenceOptimization
