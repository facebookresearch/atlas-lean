/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.SelfBoundingFunctions
import Mathlib.Tactic

/-! # Self-bounding function checks -/

open Finset Real Function
open MathlibExt.Probability.Concentration.SelfBoundingFunctions

namespace MathlibExtTest.Probability.Concentration.SelfBoundingFunctions

/-! ### Three fair coins: the number of different values -/

/-- Three independent fair coins. -/
private noncomputable def fair : Fin 3 → Bool → ℝ := fun _ _ ↦ 1 / 2

private lemma fair0 : ∀ i a, 0 ≤ fair i a := fun _ _ ↦ by norm_num [fair]

private lemma fair1 : ∀ i, ∑ a, fair i a = 1 := fun _ ↦ by
  simp only [fair, Fintype.sum_bool]
  norm_num

private lemma prodMean_fair (h : (Fin 3 → Bool) → ℝ) :
    prodMean fair h = 1 / 8 * ∑ x, h x := by
  simp only [prodMean, fair, prod_const, card_univ, Fintype.card_fin, mul_sum]
  norm_num

/-- The mean number of different values among three fair coins is `7/4`. -/
theorem mean_card_image :
    prodMean fair (fun x : Fin 3 → Bool ↦ ((univ.image x).card : ℝ)) = 7 / 4 := by
  have h : (∑ x : Fin 3 → Bool, (univ.image x).card) = 14 := by decide
  rw [prodMean_fair, ← Nat.cast_sum, h]
  norm_num

/-- The three coins show one value with probability `1/4`. -/
theorem prob_one_value :
    prodMean fair (fun x : Fin 3 → Bool ↦ if ((univ.image x).card : ℝ) ≤ 1 then 1 else 0) =
      1 / 4 := by
  have h : (univ.filter fun x : Fin 3 → Bool ↦ (univ.image x).card ≤ 1).card = 2 := by decide
  rw [prodMean_fair]
  simp only [Nat.cast_le_one, sum_boole, h]
  norm_num

/-- The lower tail of `tails_and_variance` (its item 2) for three fair coins:
`P(Z ≤ EZ - 3/4) = P(Z = 1) = 1/4`, and the bound is `exp(-(3/4)²/(2 · 7/4)) = exp(-9/56)`. -/
theorem three_coins_lower_tail :
    prodMean fair (fun x : Fin 3 → Bool ↦ if ((univ.image x).card : ℝ) ≤ 1 then 1 else 0) ≤
      exp (-(9 / 56)) := by
  have h := (tails_and_variance fair0 fair1 isSelfBounding_card_image).2.1 (3 / 4) (by norm_num)
    (by rw [mean_card_image]; norm_num)
  rw [mean_card_image, show (7 / 4 : ℝ) - 3 / 4 = 1 by norm_num,
    show (3 / 4 : ℝ) ^ 2 / (2 * (7 / 4)) = 9 / 56 by norm_num] at h
  exact h

/-- The bound `exp(-9/56) ≈ 0.85` is above the true value `1/4`. -/
theorem quarter_le_bound : prodMean fair
    (fun x : Fin 3 → Bool ↦ if ((univ.image x).card : ℝ) ≤ 1 then 1 else 0) ≤ exp (-(9 / 56)) ∧
    (1 / 4 : ℝ) < exp (-(9 / 56)) := by
  refine ⟨three_coins_lower_tail, ?_⟩
  linarith [add_one_le_exp (-(9 / 56 : ℝ))]

/-- Subadditivity of entropy for the number of different values among three fair coins. -/
theorem entropy_card_image :
    entropy fair (fun x : Fin 3 → Bool ↦ ((univ.image x).card : ℝ)) ≤
      ∑ i, prodMean fair (entropyCoord fair (fun x : Fin 3 → Bool ↦ ((univ.image x).card : ℝ)) i) :=
  entropy_le_sum_entropyCoord fair0 fair1 _ fun _ ↦ Nat.cast_nonneg _

/-! ### The zero function -/

/-- The zero function is self-bounding. -/
theorem isSelfBounding_zero {α : Type*} [Fintype α] [Nonempty α] {n : ℕ} :
    IsSelfBounding (fun _ : Fin n → α ↦ (0 : ℝ)) := by
  refine ⟨fun x i ↦ ?_, fun x ↦ ?_⟩ <;> simp [minCoord]

/-- For the zero function the mean is `0` and the moment bound reads `E 1 ≤ 1`. -/
theorem zero_function {α : Type*} [Fintype α] [Nonempty α] {n : ℕ} {p : Fin n → α → ℝ}
    (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1) (l : ℝ) :
    prodMean p (fun _ : Fin n → α ↦ (0 : ℝ)) = 0 ∧
    prodMean p (fun x ↦ exp (l * ((fun _ : Fin n → α ↦ (0 : ℝ)) x -
      prodMean p fun _ ↦ 0))) ≤ exp ((exp l - l - 1) * prodMean p fun _ ↦ 0) :=
  ⟨by simp [prodMean], prodMean_exp_le hp0 hp1 isSelfBounding_zero l⟩

/-! ### One coin -/

/-- One fair coin. -/
private noncomputable def coin : Fin 1 → Bool → ℝ := fun _ _ ↦ 1 / 2

private lemma coin0 : ∀ i a, 0 ≤ coin i a := fun _ _ ↦ by norm_num [coin]

private lemma coin1 : ∀ i, ∑ a, coin i a = 1 := fun _ ↦ by
  simp only [coin, Fintype.sum_bool]
  norm_num

/-- The score of one model on one question: `1` for `true`. -/
private noncomputable def score : Unit → Fin 1 → Bool → ℝ := fun _ _ a ↦ if a then 1 else 0

private lemma prodMean_coin (g : Bool → ℝ) :
    prodMean coin (fun x ↦ g (x 0)) = (g false + g true) / 2 := by
  rw [prodMean, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  simp [coin]
  ring

private lemma best_score (x : Fin 1 → Bool) :
    (univ.sup' univ_nonempty fun h ↦ ∑ i, score h i (x i)) = if x 0 then 1 else 0 := by
  have h : ∀ h : Unit, ∑ i, score h i (x i) = if x 0 then 1 else 0 := fun h ↦ by
    simp only [score, Fin.sum_univ_one]
  simp only [h, sup'_const]

/-- With `n = 1` and one fair coin, the moment bound is the comparison of a fair Bernoulli
variable with a Poisson variable of mean `1/2`:
`(e^{-λ/2} + e^{λ/2})/2 ≤ e^{(e^λ - λ - 1)/2}`. -/
theorem one_coin (l : ℝ) : (exp (l * (0 - 1 / 2)) + exp (l * (1 - 1 / 2))) / 2 ≤
    exp ((exp l - l - 1) * (1 / 2)) := by
  have hf := isSelfBounding_sup_sum score (fun _ _ a ↦ by unfold score; split_ifs <;> norm_num)
    (fun _ _ a ↦ by unfold score; split_ifs <;> norm_num)
  have h := prodMean_exp_le coin0 coin1 hf l
  simp only [best_score] at h
  have hm : prodMean coin (fun x ↦ if x 0 = true then (1 : ℝ) else 0) = 1 / 2 := by
    rw [prodMean_coin (fun b ↦ if b = true then (1 : ℝ) else 0)]
    norm_num
  rw [hm, prodMean_coin (fun b ↦ exp (l * ((if b = true then (1 : ℝ) else 0) - 1 / 2)))] at h
  simpa using h

/-! ### One model: a sum of independent scores -/

/-- For one model, that is a sum of independent scores in `[0, 1]`, the variance is at most the
mean. -/
theorem variance_sum_le {α : Type*} [Fintype α] [Nonempty α] {n : ℕ} {p : Fin n → α → ℝ}
    (hp0 : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1) (s : Fin n → α → ℝ)
    (hs0 : ∀ i a, 0 ≤ s i a) (hs1 : ∀ i a, s i a ≤ 1) :
    prodMean p (fun x ↦ (∑ i, s i (x i) - prodMean p fun x ↦ ∑ i, s i (x i)) ^ 2) ≤
      prodMean p (fun x ↦ ∑ i, s i (x i)) := by
  have h := (tails_and_variance hp0 hp1
    (isSelfBounding_sup_sum (H := Unit) (fun _ ↦ s) (fun _ ↦ hs0) (fun _ ↦ hs1))).2.2
  simpa using h

/-! ### A function that is not self-bounding -/

/-- Twice the indicator of `true` on one coordinate changes by `2` and is not self-bounding. -/
theorem not_isSelfBounding_two :
    ¬ IsSelfBounding (fun x : Fin 1 → Bool ↦ if x 0 then (2 : ℝ) else 0) := by
  rintro ⟨h1, -⟩
  have h := h1 (fun _ ↦ true) 0
  have hle : minCoord (fun x : Fin 1 → Bool ↦ if x 0 then (2 : ℝ) else 0) 0 (fun _ ↦ true) ≤ 0 := by
    simp [minCoord]
  simp only [ite_true] at h
  linarith

end MathlibExtTest.Probability.Concentration.SelfBoundingFunctions
