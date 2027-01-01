/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BatchSizeOneStep
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for one step of minibatch gradient descent on a quadratic model

* The signs of two fair coins as the noises of a batch of $B = 2$, under the uniform law on the
  pairs of outcomes, with $E = \mathbb{R}$, $L(w) = w + w^2/2$, $w_0 = 0$, $G = 1$ and $H = 1$: the
  noises satisfy the hypotheses with $s = 1$, and the mean change after one step is
  $-\varepsilon + 3\varepsilon^2/4$.
* In one dimension with $G = H = 1$ and $s = 10$: for $B = 1$, $10$ and $100$ the least value of
  $-\varepsilon + \frac{\varepsilon^2}{2}(1 + 10/B)$ is $-1/22$, $-1/4$ and $-5/11$, attained at
  $\varepsilon = 1/11$, $1/2$ and $10/11$.
* With $B_{\mathrm{noise}} = 10$ and any $D > 0$ and $\Delta > 0$: $(S/S_{\min}, N/N_{\min})$ is
  $(11, 11/10)$ for $B = 1$, $(2, 2)$ for $B = 10$ and $(5/4, 5)$ for $B = 40$.

The examples on the trade-off assume $D > 0$ and $\Delta > 0$; every other hypothesis is proved.
-/

namespace Cslib.MachineLearning.BatchSizeOneStep

open MeasureTheory

-- The weights `1/4` of the pairs of outcomes sum to `1`.
private lemma sum_quarter : ∑ _a : Bool × Bool, (1 / 4 : ENNReal) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  norm_num
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

-- The uniform law on the pairs of outcomes of two coins.
private noncomputable abbrev coins : Measure (Bool × Bool) :=
  (PMF.ofFintype (fun _ => 1 / 4) sum_quarter).toMeasure

-- The two noises: the signs of the two coins.
private def signs : Fin 2 → Bool × Bool → ℝ :=
  ![fun ω => if ω.1 then 1 else -1, fun ω => if ω.2 then 1 else -1]

-- Integrals under the uniform law on the pairs of outcomes.
private lemma integral_coins (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂coins =
      (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  rw [PMF.integral_eq_sum]
  simp only [PMF.ofFintype_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num
  ring

-- Two fair signs as the noises of a batch of two.
example (ε : ℝ) :
    ∫ ω, ((fun w : ℝ => w + w ^ 2 / 2) (0 - ε • (1 + ((2 : ℕ) : ℝ)⁻¹ • ∑ b, signs b ω)) -
      (fun w : ℝ => w + w ^ 2 / 2) 0) ∂coins = -ε + 3 / 4 * ε ^ 2 := by
  have hint : ∀ f : Bool × Bool → ℝ, Integrable f coins := fun f => .of_finite
  have h := expected_one_step_change coins (fun w : ℝ => w + w ^ 2 / 2) 0 1
    (ContinuousLinearMap.id ℝ ℝ) (fun x y => rfl) (fun w => by simp; ring) (B := 2)
    (by norm_num) signs 1
    (fun b v => ⟨hint _, by fin_cases b <;> simp [integral_coins, signs]⟩)
    (fun b c hbc => ⟨hint _, by
      fin_cases b <;> fin_cases c <;> first | exact absurd rfl hbc | simp [integral_coins, signs]⟩)
    (fun b => ⟨hint _, by fin_cases b <;> simp [signs]⟩) ε
  rw [h]
  norm_num
  ring

-- The best steps and the best decreases for `B = 1`, `10` and `100`.
example : (∀ ε : ℝ, -(1 / 22) ≤ -ε * 1 + ε ^ 2 / 2 * (1 + 10 / 1)) ∧
    -(1 / 11) * 1 + (1 / 11 : ℝ) ^ 2 / 2 * (1 + 10 / 1) = -(1 / 22) ∧
    (∀ ε : ℝ, -(1 / 4) ≤ -ε * 1 + ε ^ 2 / 2 * (1 + 10 / 10)) ∧
    -(1 / 2) * 1 + (1 / 2 : ℝ) ^ 2 / 2 * (1 + 10 / 10) = -(1 / 4) ∧
    (∀ ε : ℝ, -(5 / 11) ≤ -ε * 1 + ε ^ 2 / 2 * (1 + 10 / 100)) ∧
    -(10 / 11) * 1 + (10 / 11 : ℝ) ^ 2 / 2 * (1 + 10 / 100) = -(5 / 11) := by
  obtain ⟨a1, b1, -, -⟩ := best_step (g := 1) (h := 1) (s := 10) (B := 1) (by norm_num)
    (by norm_num)
  obtain ⟨a2, b2, -, -⟩ := best_step (g := 1) (h := 1) (s := 10) (B := 10) (by norm_num)
    (by norm_num)
  obtain ⟨a3, b3, -, -⟩ := best_step (g := 1) (h := 1) (s := 10) (B := 100) (by norm_num)
    (by norm_num)
  norm_num at a1 b1 a2 b2 a3 b3 ⊢
  exact ⟨a1, a2, a3⟩

-- The trade-off with `B_noise = 10` for `B = 1`, `10` and `40`.
example (D Δ : ℝ) (hD : 0 < D) (hΔ : 0 < Δ) :
    D * (1 + 10 / 1) / Δ / (D / Δ) = 11 ∧ 1 * (D * (1 + 10 / 1) / Δ) / (D * 10 / Δ) = 11 / 10 ∧
    D * (1 + 10 / 10) / Δ = 2 * (D / Δ) ∧ 10 * (D * (1 + 10 / 10) / Δ) = 2 * (D * 10 / Δ) ∧
    D * (1 + 10 / 40) / Δ / (D / Δ) = 5 / 4 ∧ 40 * (D * (1 + 10 / 40) / Δ) / (D * 10 / Δ) = 5 := by
  obtain ⟨-, -, -, h10⟩ := steps_examples_tradeoff (Bn := 10) (B := 10) hD hΔ (by norm_num)
    (by norm_num)
  obtain ⟨hS, hN⟩ := h10 rfl
  refine ⟨?_, ?_, hS, hN, ?_, ?_⟩ <;> field_simp <;> ring

end Cslib.MachineLearning.BatchSizeOneStep
