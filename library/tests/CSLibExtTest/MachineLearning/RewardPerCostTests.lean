/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.RewardPerCost
import MathlibExt.Probability.FiniteProbability
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Reward per unit of cost: tests

* With the reward `0`, the price `0` is the zero of `F`, so no policy has a positive reward per
  unit of cost, and only the reference attains `0`.
* With a constant cost, one step of the iteration from a price at most `λ*` reaches `λ*`.
* Without a penalty, two answers of reward `1` and costs `1` and `2`: no policy has a ratio above
  `1`, and the first answer alone has the ratio `1`.
* Entropy per unit of time: two answers with the reference `1/2`, `β = 1`, rewards `log 2` and
  costs `1` and `2`: the zero of `F` is the logarithm of the golden ratio.
* From any starting price there is a sequence that satisfies the recurrence of the iteration.
-/

public section

namespace CSLibExtTest.MachineLearning.RewardPerCostTests

open MeasureTheory Cslib.MachineLearning.RewardPerCost

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- With the reward `0`, `F(0) = 0`.
theorem regularizedValue_zero (q : PMF Y) (l : Y → ℝ) (β : ℝ) :
    regularizedValue q (fun _ ↦ 0) l β 0 = 0 := by
  simp [regularizedValue, MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one]

-- With the reward `0`, every policy has reward per unit of cost at most `0`, with equality only
-- at the reference.
example (q : PMF Y) (l : Y → ℝ) (hl : ∀ y, 0 < l y) {β : ℝ} (hβ : 0 < β) (π : PMF Y) :
    rewardPerCost q (fun _ ↦ 0) l β π ≤ 0 ∧
      (rewardPerCost q (fun _ ↦ 0) l β π = 0 ↔ π = pricedPolicy q (fun _ ↦ 0) l β 0) ∧
      ∀ y, (pricedPolicy q (fun _ ↦ 0) l β 0 y).toReal = (q y).toReal := by
  obtain ⟨h1, h2, h3⟩ := reward_per_cost_optimal q (fun _ ↦ 0) l hl hβ (regularizedValue_zero q l β)
  refine ⟨by exact_mod_cast h1 π, by exact_mod_cast h2 π, fun y ↦ ?_⟩
  rw [h3]
  simp

-- With a constant cost `c`, one step from a price at most `λ*` reaches `λ*`.
example (q : PMF Y) (r : Y → ℝ) {c : ℝ} (hc : 0 < c) {β : ℝ} (hβ : 0 < β) {lam : ℝ}
    (h0 : regularizedValue q r (fun _ ↦ c) β lam = 0) (s : ℕ → ℝ)
    (hs : ∀ k, (s (k + 1) : EReal) =
      rewardPerCost q r (fun _ ↦ c) β (pricedPolicy q r (fun _ ↦ c) β (s k)))
    (hs0 : s 0 ≤ lam) : s 1 = lam := by
  obtain ⟨hup, -, hrate, -⟩ := (reward_per_cost_iteration q r (fun _ ↦ c) (fun _ ↦ hc) hβ h0).2
    s hs
  have h := hrate 0 c c (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hs0
  rw [div_self hc.ne', sub_self, zero_mul] at h
  linarith [hup 0]

-- Without a penalty: two answers of reward `1` and costs `1` and `2`.
example (π : PMF (Fin 2)) :
    (∑ y : Fin 2, (π y).toReal * 1) / (∑ y : Fin 2, (π y).toReal * ![(1 : ℝ), 2] y) ≤ 1 ∧
      (∑ z : Fin 2, ((PMF.pure (0 : Fin 2)) z).toReal * 1) /
        (∑ z : Fin 2, ((PMF.pure (0 : Fin 2)) z).toReal * ![(1 : ℝ), 2] z) = 1 := by
  have hl : ∀ y, (0 : ℝ) < ![(1 : ℝ), 2] y := fun y ↦ by fin_cases y <;> norm_num
  obtain ⟨h1, h2⟩ := exists_answer_ratio_ge (fun _ ↦ (1 : ℝ)) ![(1 : ℝ), 2] hl
  obtain ⟨y, -, hy⟩ := h1 π
  refine ⟨hy.trans ?_, ?_⟩
  · fin_cases y <;> norm_num
  · have h := h2 0
    simp only [Matrix.cons_val_zero, div_one] at h
    exact h

-- Two answers with the reference `1/2`, `β = 1`, rewards `log 2` and costs `1` and `2`: `F`
-- vanishes at the logarithm of the golden ratio, the greatest entropy per unit of time.
example (q : PMF (Fin 2)) (hq : ∀ y, (q y).toReal = 1 / 2) :
    regularizedValue q (fun _ ↦ Real.log 2) ![1, 2] 1 (Real.log Real.goldenRatio) = 0 := by
  have hφ := Real.goldenRatio_pos
  have h1 : Real.exp ((Real.log 2 - Real.log Real.goldenRatio * 1) / 1) =
      2 * (Real.goldenRatio)⁻¹ := by
    rw [mul_one, div_one, Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log hφ, div_eq_mul_inv]
  have h2 : Real.exp ((Real.log 2 - Real.log Real.goldenRatio * 2) / 1) =
      2 * ((Real.goldenRatio)⁻¹ * (Real.goldenRatio)⁻¹) := by
    rw [div_one, mul_two, Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hφ,
      div_eq_mul_inv, mul_inv]
  have h3 : (Real.goldenRatio)⁻¹ + (Real.goldenRatio)⁻¹ * (Real.goldenRatio)⁻¹ = 1 := by
    have h : ∀ φ : ℝ, 0 < φ → φ ^ 2 = φ + 1 → φ⁻¹ + φ⁻¹ * φ⁻¹ = 1 := fun φ h0 h ↦ by
      field_simp
      linarith
    exact h _ hφ Real.goldenRatio_sq
  have h4 : ∑ y, (q y).toReal *
      Real.exp ((Real.log 2 - Real.log Real.goldenRatio * ![1, 2] y) / 1) = 1 := by
    rw [Fin.sum_univ_two, hq, hq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h1, h2]
    linarith
  rw [regularizedValue, h4, Real.log_one, mul_zero]

-- From any starting price there is a sequence that satisfies the recurrence.
example (q : PMF Y) (r l : Y → ℝ) (hl : ∀ y, 0 < l y) {β : ℝ} (hβ : 0 < β) {lam : ℝ}
    (h0 : regularizedValue q r l β lam = 0) (t₀ : ℝ) :
    ∃ s : ℕ → ℝ, s 0 = t₀ ∧
      ∀ k, (s (k + 1) : EReal) = rewardPerCost q r l β (pricedPolicy q r l β (s k)) := by
  have h := (reward_per_cost_iteration q r l hl hβ h0).1
  exact ⟨fun k ↦ Nat.rec t₀ (fun _ t ↦ t + regularizedValue q r l β t /
    ∑ y, (pricedPolicy q r l β t y).toReal * l y) k, rfl, fun k ↦ (h _).symm⟩

end CSLibExtTest.MachineLearning.RewardPerCostTests
