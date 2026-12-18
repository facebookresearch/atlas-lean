/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.HedgeTimeVarying

/-!
# Tests for exponential weights with time-varying learning rates

* **Basic values:** the cumulative loss of a constant loss (the cumulative loss of Follow the
  Leader's module), the weights of the first round, and the potential of the zero vector.
* **Lemma 2.3** at zero distances, where the left side is `0`.
* **Theorem 2.3** for two experts and one round, and for the absolute loss on `[0, 1]`.
* **Theorem 2.4** for the absolute loss, and **Corollary 2.4** for the absolute loss and a positive
  loss of the chosen expert.
* **Non-increasing rates:** the general loss bound with a constant rate, and Lemma 2.3 for one
  expert.
* **The forecaster at a later round:** with two experts predicting `0` and `1` and the losses
  `(0, 1)` of round `0`, the prediction of round `1` is `1 / (1 + e^{η₁})`, whatever `η₀`, and the
  loss over two rounds is `1/2 + 1 / (1 + e^{η₁})`.
* **Boundary values:** with no experts the potential, the weighted loss and the prediction are `0`
  while the forecaster's loss is `∑ t, loss 0 y_t`; the potential at the rate `0`; one expert is
  followed exactly; the losses over zero rounds are `0`.
-/

namespace CSLibExtTest.MachineLearning.HedgeTimeVarying

open Finset Real Cslib.MachineLearning.Hedge Cslib.MachineLearning.ExponentialWeights
open Cslib.MachineLearning.FollowTheLeader (cumLoss)

/-- A constant loss `c` accumulates to `t c` before round `t`. -/
example (c : ℝ) (t : ℕ) (i : Fin 3) : cumLoss (fun _ _ ↦ c) t i = t * c := by
  simp [cumLoss]

/-- In the first round all weights are `1`. -/
example (η : ℕ → ℝ) (ℓ : ℕ → Fin 3 → ℝ) (i : Fin 3) : tvWeights η ℓ 0 i = 1 := by
  simp [tvWeights, cumLoss]

/-- The potential of the zero vector is `0`. -/
example (x : ℝ) : potential (0 : Fin 4 → ℝ) x = 0 := potential_zero x

/-- Lemma 2.3 with all distances `0`: the left side is `log (N / N) = 0`. -/
example {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    Real.log ((∑ _i : Fin 2, Real.exp (-α * 0)) / ∑ _j : Fin 2, Real.exp (-β * 0)) ≤
      (β - α) / α * Real.log 2 := by
  have h := log_sum_exp_div_le (n := 2) (by norm_num) hα hαβ (fun _ ↦ 0) (by simp)
  simpa using h

/-- Theorem 2.3 in its linear form for two experts and one round. -/
example (ℓ : ℕ → Fin 2 → ℝ) (hℓ : ∀ t i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    tvAlgLoss (fun t ↦ Real.sqrt (8 * Real.log 2 / (t + 1))) ℓ 1 ≤
      cumLoss ℓ 1 i + 2 * Real.sqrt (1 / 2 * Real.log 2) + Real.sqrt (Real.log 2 / 8) := by
  have h := tvAlgLoss_le_sqrt (n := 2) le_rfl ℓ hℓ one_pos i
  simpa using h

/-- The absolute loss against a binary outcome, `|p - c|` with `c = 1` for `true` and `0` for
`false`. -/
noncomputable def absLoss (p : ℝ) (b : Bool) : ℝ := |p - if b then 1 else 0|

theorem convexOn_absLoss (b : Bool) : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun p ↦ absLoss p b := by
  have h : ConvexOn ℝ Set.univ fun p : ℝ ↦ |p - if b then 1 else 0| := by
    have := convexOn_univ_norm.comp_affineMap
      (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (if b then (1 : ℝ) else 0))
    refine this.congr fun p _ ↦ ?_
    simp [Real.norm_eq_abs]
  exact h.subset (Set.subset_univ _) (convex_Icc 0 1)

theorem absLoss_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    absLoss p b ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hp
  cases b <;> simp only [absLoss, Bool.false_eq_true, ite_false, ite_true] <;>
    constructor <;> [positivity; (rw [abs_le]; constructor <;> linarith);
      positivity; (rw [abs_le]; constructor <;> linarith)]

/-- Theorem 2.3 for the absolute loss on `[0, 1]` against binary outcomes, with three experts. -/
example (f : ℕ → Fin 3 → ℝ) (hf : ∀ t i, f t i ∈ Set.Icc (0 : ℝ) 1) (y : ℕ → Bool)
    {T : ℕ} (hT : 0 < T) (i : Fin 3) :
    forecasterLoss (fun t ↦ Real.sqrt (8 * Real.log 3 / (t + 1))) absLoss f y T ≤
      cumLoss (fun s j ↦ absLoss (f s j) (y s)) T i + 2 * Real.sqrt (T / 2 * Real.log 3) +
        Real.sqrt (Real.log 3 / 8) :=
  forecasterLoss_le (by norm_num) absLoss convexOn_absLoss (fun _ hp b ↦ absLoss_mem hp b) f hf y
    hT i

/-- Theorem 2.4 for the absolute loss with the rate `1`. -/
example (f : ℕ → Fin 3 → ℝ) (hf : ∀ t i, f t i ∈ Set.Icc (0 : ℝ) 1) (y : ℕ → Bool) (T : ℕ)
    (i : Fin 3) :
    forecasterLoss (fun _ ↦ 1) absLoss f y T ≤
      (1 * cumLoss (fun s j ↦ absLoss (f s j) (y s)) T i + Real.log 3) / (1 - Real.exp (-1)) :=
  forecasterLoss_le_of_const (by norm_num) absLoss convexOn_absLoss
    (fun _ hp b ↦ absLoss_mem hp b) f hf y one_pos T i

/-- Corollary 2.4 for the absolute loss: an expert with positive loss `L` gives the bound
`L + √(2 L log 3) + log 3`. -/
example (f : ℕ → Fin 3 → ℝ) (hf : ∀ t i, f t i ∈ Set.Icc (0 : ℝ) 1) (y : ℕ → Bool) (T : ℕ)
    {L : ℝ} (hL : 0 < L) (hbest : ∃ i, cumLoss (fun s j ↦ absLoss (f s j) (y s)) T i = L) :
    forecasterLoss (fun _ ↦ Real.log (1 + Real.sqrt (2 * Real.log 3 / L))) absLoss f y T ≤
      L + Real.sqrt (2 * L * Real.log 3) + Real.log 3 := by
  have h := forecasterLoss_sub_le_tuned (n := 3) (by norm_num) absLoss convexOn_absLoss
    (fun _ hp b ↦ absLoss_mem hp b) f hf y T hL hbest
  simpa using h

/-- The general bound with the constant rate `1`: the loss over `T ≥ 1` rounds is at most
`L_i + log 2 + T / 8`. -/
example (ℓ : ℕ → Fin 2 → ℝ) (hℓ : ∀ t i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) {T : ℕ} (hT : 0 < T)
    (i : Fin 2) :
    tvAlgLoss (fun _ ↦ 1) ℓ T ≤ cumLoss ℓ T i + Real.log 2 + T / 8 := by
  have h := tvAlgLoss_le (n := 2) (by norm_num) (fun _ ↦ one_pos) antitone_const ℓ hℓ hT i
  simpa using h

/-- Lemma 2.3 for one expert at a nonpositive distance `d`, where the hypothesis
`e^{-α d} ≥ 1` holds and the right side is `0`. -/
example {α β d : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hd : d ≤ 0) :
    Real.log ((∑ _i : Fin 1, Real.exp (-α * d)) / ∑ _j : Fin 1, Real.exp (-β * d)) ≤
      (β - α) / α * Real.log (1 : ℕ) :=
  log_sum_exp_div_le (n := 1) (by norm_num) hα hαβ (fun _ ↦ d)
    (by rw [Fin.sum_univ_one]; exact Real.one_le_exp (by nlinarith))

/-- Two experts predicting `0` and `1` in every round, with the outcome `false` in round `0`: the
losses of round `0` are `(0, 1)`, and the prediction of round `1` reweights them with the rate
`η 1` of that round, whatever `η 0` is. -/
theorem prediction_one_of_two (η : ℕ → ℝ) (y : ℕ → Bool) (hy : y 0 = false) :
    prediction η absLoss (fun _ ↦ ![(0 : ℝ), 1]) y 1 = 1 / (1 + Real.exp (η 1)) := by
  have he : Real.exp (-η 1) * Real.exp (η 1) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpos := Real.exp_pos (η 1)
  simp only [prediction, Finset.centerMass, tvWeights, cumLoss, Fin.sum_univ_two, sum_range_one,
    absLoss, hy, Bool.false_eq_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_zero, abs_zero, abs_one, mul_zero, mul_one, Real.exp_zero, smul_eq_mul]
  field_simp
  nlinarith [he]

/-- With the same experts and the outcome `false` in both rounds, the forecaster predicts `1/2` and
then `1 / (1 + e^{η₁})`, so its loss over two rounds is their sum. -/
example (η : ℕ → ℝ) :
    forecasterLoss η absLoss (fun _ ↦ ![(0 : ℝ), 1]) (fun _ ↦ false) 2 =
      1 / 2 + 1 / (1 + Real.exp (η 1)) := by
  have h1 := prediction_one_of_two η (fun _ ↦ false) rfl
  have h0 : prediction η absLoss (fun _ ↦ ![(0 : ℝ), 1]) (fun _ ↦ false) 0 = 1 / 2 := by
    simp only [prediction, Finset.centerMass, tvWeights, cumLoss, Fin.sum_univ_two, range_zero,
      sum_empty, mul_zero, Real.exp_zero, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hpos : 0 < 1 / (1 + Real.exp (η 1)) := by positivity
  simp only [forecasterLoss, sum_range_succ, range_zero, sum_empty, zero_add, h0, h1, absLoss,
    Bool.false_eq_true, ite_false, sub_zero, abs_of_pos hpos]
  norm_num

/-- With no experts the potential is `0`. -/
example (S : Fin 0 → ℝ) (x : ℝ) : potential S x = 0 := by
  simp [potential]

/-- At the rate `0` the potential is `0`, by the convention `x / 0 = 0`. -/
example (S : Fin 3 → ℝ) : potential S 0 = 0 := by
  simp [potential]

/-- With no experts the weighted loss is `0` and the prediction is the zero vector. -/
example (η : ℕ → ℝ) (ℓ : ℕ → Fin 0 → ℝ) (T : ℕ) : tvAlgLoss η ℓ T = 0 := by
  simp [tvAlgLoss, roundLoss, total]

example (η : ℕ → ℝ) (loss : ℝ → Bool → ℝ) (f : ℕ → Fin 0 → ℝ) (y : ℕ → Bool) (t : ℕ) :
    prediction η loss f y t = 0 := by
  simp [prediction, Finset.centerMass]

/-- With no experts and the constant loss `1`, the forecaster loses `1` in each round, although the
weighted loss is `0`. -/
example (η : ℕ → ℝ) (f : ℕ → Fin 0 → ℝ) (y : ℕ → Bool) (T : ℕ) :
    forecasterLoss η (fun _ _ ↦ (1 : ℝ)) f y T = T := by
  simp [forecasterLoss]

/-- With one expert the forecaster predicts what the expert predicts. -/
example (η : ℕ → ℝ) (loss : ℝ → Bool → ℝ) (f : ℕ → Fin 1 → ℝ) (y : ℕ → Bool) (t : ℕ) :
    prediction η loss f y t = f t 0 := by
  have hpos := Real.exp_pos (-η t * cumLoss (fun s i ↦ loss (f s i) (y s)) t 0)
  simp only [prediction, Finset.centerMass, tvWeights, Fin.sum_univ_one, smul_eq_mul]
  field_simp

/-- Over zero rounds both losses are `0`. -/
example (η : ℕ → ℝ) (loss : ℝ → Bool → ℝ) (f : ℕ → Fin 2 → ℝ) (y : ℕ → Bool) :
    forecasterLoss η loss f y 0 = 0 ∧ tvAlgLoss η (fun s i ↦ loss (f s i) (y s)) 0 = 0 := by
  simp [forecasterLoss, tvAlgLoss]

/-- The forecaster's predictions stay in `[0, 1]`. -/
example (η : ℕ → ℝ) (f : ℕ → Fin 3 → ℝ) (hf : ∀ t i, f t i ∈ Set.Icc (0 : ℝ) 1) (y : ℕ → Bool)
    (t : ℕ) : prediction η absLoss f y t ∈ Set.Icc (0 : ℝ) 1 :=
  prediction_mem (by norm_num) (convex_Icc 0 1) η absLoss f hf y t

end CSLibExtTest.MachineLearning.HedgeTimeVarying
