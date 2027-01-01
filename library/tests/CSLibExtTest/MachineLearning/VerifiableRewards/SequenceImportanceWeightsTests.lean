/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.SequenceImportanceWeights
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.NormNum

/-!
# Tests for sequence importance weights and truncated ratios

* For $c = 10^{-3}$ and $H = 4000$, $(1 + c)^H$ lies between $54$ and $55$.
* An engine that draws each of two tokens with probability $1/2$ after every prefix, so that its
  tokens are independent uniform draws, and a trainer that draws them with probabilities $3/4$ and
  $1/4$ after every prefix, so that its tokens are independent: the token second moment is $5/4$,
  and for answers of $2$ tokens the sequence weight has mean $1$ and mean square $25/16$.
* A ratio of mean $1$ equal to $3$ with probability $1/201$ and to $99/100$ otherwise, truncated at
  $C = 2$: the truncation removes the mean $1/201$, and the bound is $1/200$.

The examples assume no hypothesis; every hypothesis of the theorems is proved.
-/

open MeasureTheory Cslib.MachineLearning.VerifiableRewards
open Cslib.MachineLearning.TokenLevelKL (seqLaw)
open CSLibExt.Privacy.RenyiDifferentialPrivacy (renyiMomentReal)

example : (54 : ℝ) < (1 + 1 / 1000) ^ 4000 ∧ ((1 : ℝ) + 1 / 1000) ^ 4000 < 55 := by
  have h1 : (1.105 : ℝ) ≤ (1 + 1 / 1000) ^ 100 := by norm_num
  have h2 : ((1 : ℝ) + 1 / 1000) ^ 100 ≤ 1.10513 := by norm_num
  have e : ((1 : ℝ) + 1 / 1000) ^ 4000 = ((1 + 1 / 1000) ^ 100) ^ 40 := by rw [← pow_mul]
  rw [e]
  constructor
  · calc (54 : ℝ) < 1.105 ^ 40 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 40
  · calc _ ≤ (1.10513 : ℝ) ^ 40 := pow_le_pow_left₀ (by positivity) h2 40
      _ < 55 := by norm_num

-- The engine: each of the two tokens with probability `1/2`, after every prefix.
private noncomputable def engine : (t : ℕ) → (Fin t → Bool) → PMF Bool := fun _ _ =>
  PMF.ofFintype (fun _ => 2⁻¹) (by simp [ENNReal.mul_inv_cancel])

-- The trainer: the token `true` with probability `3/4`, after every prefix.
private noncomputable def trainer : (t : ℕ) → (Fin t → Bool) → PMF Bool := fun _ _ =>
  PMF.ofFintype (fun b => if b then 3 / 4 else 1 / 4) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num))

-- The engine gives positive probability to both tokens.
private theorem engine_supp : ∀ t h v, engine t h v = 0 → trainer t h v = 0 := by
  intro t h v hv
  simp [engine] at hv

-- The token second moment of the trainer against the engine is `5/4` after every prefix.
private theorem moment_trainer (t : ℕ) (h : Fin t → Bool) :
    renyiMomentReal (trainer t h) (engine t h) 2 = 1 + 1 / 4 := by
  simp only [renyiMomentReal, engine, trainer, PMF.ofFintype_apply, Fintype.sum_bool]
  rw [show (2 : ℝ) - 1 = 1 by norm_num]
  simp only [Real.rpow_two, Real.rpow_one]
  norm_num [ENNReal.toReal_div]

example : renyiMomentReal (trainer 0 (fun k => k.elim0)) (engine 0 (fun k => k.elim0)) 2 = 5 / 4 ∧
    ∑ y, (seqLaw engine 2 y).toReal * seqWeight trainer engine 2 y = 1 ∧
    ∑ y, (seqLaw engine 2 y).toReal * seqWeight trainer engine 2 y ^ 2 = 25 / 16 := by
  refine ⟨by rw [moment_trainer]; norm_num, sum_mul_seqWeight engine_supp 2, ?_⟩
  rw [sum_mul_seqWeight_sq_eq engine_supp (by norm_num : (0 : ℝ) ≤ 1 / 4) 2
    fun t _ h => moment_trainer t h]
  norm_num

-- The law of the ratio: `true` with probability `1/201`.
private noncomputable def coin : PMF Bool :=
  PMF.ofFintype (fun b => if b then 1 / 201 else 200 / 201) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num))

-- The ratio: `3` on `true` and `99/100` on `false`.
private noncomputable def ratio (b : Bool) : ℝ := if b then 3 else 99 / 100

example : ∫ b, max (ratio b - 2) 0 ∂coin.toMeasure = 1 / 201 ∧
    (∫ b, ratio b ^ 2 ∂coin.toMeasure - 1) / (4 * (2 - 1)) = 1 / 200 ∧
    ∫ b, max (ratio b - 2) 0 ∂coin.toMeasure ≤
      (∫ b, ratio b ^ 2 ∂coin.toMeasure - 1) / (4 * (2 - 1)) := by
  have hmean : ∫ b, ratio b ∂coin.toMeasure = 1 := by
    rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp only [coin, ratio, PMF.ofFintype_apply, ite_true, Bool.false_eq_true, ite_false,
      smul_eq_mul]
    norm_num [ENNReal.toReal_div]
  refine ⟨?_, ?_, integral_excess_le (by norm_num) MemLp.of_discrete hmean⟩
  · rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp only [coin, ratio, PMF.ofFintype_apply, ite_true, Bool.false_eq_true, ite_false,
      smul_eq_mul]
    norm_num [ENNReal.toReal_div]
  · rw [PMF.integral_eq_sum, Fintype.sum_bool]
    simp only [coin, ratio, PMF.ofFintype_apply, ite_true, Bool.false_eq_true, ite_false,
      smul_eq_mul]
    norm_num [ENNReal.toReal_div]
