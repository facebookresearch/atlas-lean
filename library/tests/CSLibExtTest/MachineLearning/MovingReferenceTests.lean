/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MovingReference

/-!
# Tests for a moving reference

* Two answers with the uniform reference and the reward $1$ on the first answer: two rounds with
  the coefficient $1/\log 2$ give the first answer the probability $4/5$, as one round with
  $1/(2\log 2)$; one round gives $2/3$.
* No round, $t = 0$, is the reference, and one round is the tuned policy.
* A constant reward leaves the reference unchanged in every round.
* A reference with a zero: the point mass at the second answer stays there, whatever the reward,
  and the probability of its best answer tends to $1$.
* Natural gradient: the logits $t \cdot (\log 2, 0)$ give the first answer the probability
  $2^t/(2^t + 1)$, the policy tuned from the uniform reference with the coefficient $1/t$.
* The example of plain policy gradient, for a reference with the values $(1/2, 1/3, 1/6)$ and the
  step $\eta = 1$.

Every hypothesis is proved.
-/

open Cslib.MachineLearning.KLRegularizedReward Cslib.MachineLearning.MovingReference
open InformationTheory (klDiv)
open Real (log exp softmax)

namespace CSLibExtTest.MachineLearning.MovingReference

/-! ### Two answers -/

-- The uniform reference on two answers.
private noncomputable def μ₀ : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

private theorem μ₀_apply (b : Bool) : (μ₀ b).toReal = 1 / 2 := by
  simp [μ₀, PMF.ofFintype_apply]

-- The reward `1` on the first answer.
private noncomputable def r₀ : Unit × Bool → ℝ := fun p => if p.2 then 1 else 0

-- The probability of the first answer under a tilt of the uniform reference.
private theorem tilt_true (b : ℝ) :
    (optimalPolicy r₀ (fun _ => μ₀) b () true).toReal = exp (1 / b) / (exp (1 / b) + 1) := by
  rw [optimalPolicy_toReal, partitionFunction, Fintype.sum_bool]
  simp only [μ₀_apply, r₀, Bool.false_eq_true, ↓reduceIte, zero_div, Real.exp_zero]
  have := Real.exp_pos (1 / b)
  field_simp

-- Two rounds with the coefficient `1 / log 2` give `4/5`, as one round with `1 / (2 log 2)`.
example : (roundsPolicy (fun _ => r₀) (fun _ => 1 / log 2) (fun _ => μ₀) 2 () true).toReal =
      4 / 5 ∧
    roundsPolicy (fun _ => r₀) (fun _ => 1 / log 2) (fun _ => μ₀) 2 =
      optimalPolicy r₀ (fun _ => μ₀) (1 / (2 * log 2)) := by
  have h := (roundsPolicy_eq (fun _ : Unit => μ₀)).2.2.1 r₀ (1 / log 2) 2
  have e : 1 / log 2 / ((2 : ℕ) : ℝ) = 1 / (2 * log 2) := by push_cast; ring
  rw [e] at h
  refine ⟨?_, h⟩
  rw [h, tilt_true]
  have hl : 1 / (1 / (2 * log 2)) = log 4 := by
    rw [one_div_one_div, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [hl, Real.exp_log (by norm_num)]
  norm_num

-- One round with the coefficient `1 / log 2` gives `2/3`.
example : (roundsPolicy (fun _ => r₀) (fun _ => 1 / log 2) (fun _ => μ₀) 1 () true).toReal =
    2 / 3 := by
  rw [(roundsPolicy_eq (fun _ : Unit => μ₀)).2.2.1 r₀ (1 / log 2) 1, tilt_true]
  rw [show 1 / (1 / log 2 / ((1 : ℕ) : ℝ)) = log 2 by push_cast; field_simp,
    Real.exp_log (by norm_num)]
  norm_num

/-! ### No round, one round, constant rewards -/

-- With no round the policy is the reference.
example (r : ℕ → Unit × Bool → ℝ) (β : ℕ → ℝ) :
    roundsPolicy r β (fun _ => μ₀) 0 = fun _ => μ₀ := rfl

-- One round is the policy tuned with the coefficient of the round.
example (r : Unit × Bool → ℝ) (b : ℝ) :
    roundsPolicy (fun _ => r) (fun _ => b) (fun _ => μ₀) 1 = optimalPolicy r (fun _ => μ₀) b := by
  rw [(roundsPolicy_eq (fun _ : Unit => μ₀)).2.2.1 r b 1]
  simp

-- A constant reward leaves the reference unchanged in every round.
example (c b : ℝ) (t : ℕ) :
    roundsPolicy (fun _ => fun _ : Unit × Bool => c) (fun _ => b) (fun _ : Unit => μ₀) t =
      fun _ => μ₀ := by
  rw [(roundsPolicy_eq (fun _ : Unit => μ₀)).2.2.1 (fun _ => c) b t]
  funext u
  refine PMF.ext fun y => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).1 ?_
  rw [optimalPolicy_toReal, partitionFunction, Fintype.sum_bool, μ₀_apply, μ₀_apply, μ₀_apply]
  have := Real.exp_pos (c / (b / t))
  field_simp
  ring

/-! ### A reference with a zero -/

-- The point mass at the second answer stays there, whatever the reward and the coefficients.
example (r : ℕ → Unit × Bool → ℝ) (β : ℕ → ℝ) (t : ℕ) :
    roundsPolicy r β (fun _ => PMF.pure false) t () true = 0 := by
  rw [(roundsPolicy_eq (fun _ : Unit => PMF.pure false)).1 r β t,
    optimalPolicy_eq_zero_iff]
  simp

-- Its only answer is the best one, and its probability tends to `1`.
open Classical in
example {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto (fun t : ℕ => ∑ y ∈ Finset.univ.filter
        (fun y => PMF.pure false y ≠ 0 ∧ ∀ y', PMF.pure false y' ≠ 0 → r₀ ((), y') ≤ r₀ ((), y)),
      (roundsPolicy (fun _ => r₀) (fun _ => b) (fun _ => PMF.pure false) t () y).toReal)
      Filter.atTop (nhds 1) := by
  convert (roundsPolicy_eq (fun _ : Unit => PMF.pure false)).2.2.2 r₀ hb ()

/-! ### Natural gradient -/

-- The logits `t (log 2, 0)` give the first answer the probability `2^t / (2^t + 1)`.
example (t : ℕ) :
    softmax (fun y : Bool => (t : ℝ) * (if y then log 2 else 0)) true = 2 ^ t / (2 ^ t + 1) ∧
    softmax (fun y : Bool => (t : ℝ) * (if y then log 2 else 0)) true =
      (optimalPolicy (fun p : Unit × Bool => if p.2 then log 2 else 0) (fun _ => μ₀)
        (1 * t)⁻¹ () true).toReal := by
  have h := softmax_naturalGradient (z := fun k (y : Bool) => (k : ℝ) * (if y then log 2 else 0))
    (r := fun y => if y then log 2 else 0) (η := 1) (μ := μ₀)
    (fun k => ⟨0, fun y => by push_cast; ring⟩)
    (fun y => by
      rw [μ₀_apply, Real.softmax]
      simp) t true
  refine ⟨?_, h⟩
  rw [Real.softmax, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Real.exp_zero]
  rw [← Real.log_pow, Real.exp_log (by positivity)]

/-! ### Plain policy gradient -/

-- The reference `(1/2, 1/3, 1/6)`.
private noncomputable def μ₁ : PMF (Fin 3) :=
  PMF.ofFintype (fun y => ENNReal.ofReal (![1 / 2, 1 / 3, 1 / 6] y)) (by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private theorem μ₁_apply (y : Fin 3) : (μ₁ y).toReal = ![1 / 2, 1 / 3, 1 / 6] y := by
  rw [μ₁, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  fin_cases y <;> norm_num

-- With the step `η = 1`, the stepped policy is not tuned from the reference with the reward
-- `(1, 0, 0)`, and some policy tuned with that reward and a coefficient `β > 0` is strictly closer
-- to the reference.
example :
    (∀ β : ℝ, optimalPolicy (fun p : Unit × Fin 3 => ![1 / 4, -1 / 6, -1 / 12] p.2)
      (fun _ => μ₁) 1⁻¹ ≠ optimalPolicy (fun p : Unit × Fin 3 => ![1, 0, 0] p.2) (fun _ => μ₁) β) ∧
    ∃ β : ℝ, 0 < β ∧
      (klDiv (optimalPolicy (fun p : Unit × Fin 3 => ![1, 0, 0] p.2) (fun _ => μ₁) β ()).toMeasure
          μ₁.toMeasure).toReal <
        (klDiv (optimalPolicy (fun p : Unit × Fin 3 => ![1 / 4, -1 / 6, -1 / 12] p.2)
          (fun _ => μ₁) 1⁻¹ ()).toMeasure μ₁.toMeasure).toReal := by
  obtain ⟨-, -, h3, h4⟩ := policyGradient_leaves_path μ₁_apply 1
  obtain ⟨β, hβ, -, hlt⟩ := h4 one_pos
  exact ⟨h3 one_ne_zero, β, hβ, hlt⟩

end CSLibExtTest.MachineLearning.MovingReference
