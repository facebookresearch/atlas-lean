/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sampling.DistortionFreeWatermark
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the distortion-free watermark

Exact values for the choice by the largest $u_y^{1/p(y)}$ with independent seeds uniform on
$[0, 1]$:

* for the law $(2/3, 1/3)$ on two tokens, the first token is chosen with probability $2/3$;
* the series $H$ is $3/2$ at $2$ and $25/12$ at $4$;
* the mean score of the chosen token is $3/2$ for a fair choice between two tokens, $25/12$ for
  the uniform law on $4$ tokens, and $1$ for a certain next token;
* for an unmarked text, a score exceeds $1$ with probability $e^{-1}$, and a text of $50$ tokens
  has a total score of at least $75$ with probability at most $(3/2)^{50} e^{-25}$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.Sampling.DistortionFreeWatermark

open Cslib.MachineLearning.Sampling.DistortionFreeWatermark Finset MeasureTheory
open scoped BigOperators ENNReal

-- The uniform law on `n + 1` tokens.
private noncomputable def uniform (n : ℕ) : PMF (Fin (n + 1)) :=
  PMF.ofFintype (fun _ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

-- The law with masses two thirds and one third on two tokens.
private noncomputable def twoThirds : PMF (Fin 2) :=
  PMF.ofFintype ![ENNReal.ofReal (2 / 3), ENNReal.ofReal (1 / 3)] (by
    rw [Fin.sum_univ_two]
    change ENNReal.ofReal (2 / 3) + ENNReal.ofReal (1 / 3) = 1
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

-- Every token of the uniform law has positive probability.
private theorem uniform_ne_zero (n : ℕ) (y : Fin (n + 1)) : uniform n y ≠ 0 := by
  simp [uniform]

-- The number of tokens of positive probability of the uniform law.
private theorem card_uniform (n : ℕ) : #{y | uniform n y ≠ 0} = n + 1 := by
  rw [filter_true_of_mem fun y _ => uniform_ne_zero n y, card_univ, Fintype.card_fin]

-- The uniform law on `n + 1` tokens gives each token the mass `1 / (n + 1)`.
private theorem uniform_toReal (n : ℕ) (y : Fin (n + 1)) :
    (uniform n y).toReal = 1 / (((n + 1 : ℕ) : ℝ)) := by
  simp only [uniform, PMF.ofFintype_apply, ENNReal.toReal_inv, one_div]
  norm_cast

/-- With independent seeds uniform on $[0, 1]$, the law $(2/3, 1/3)$ chooses its first token with
probability $2/3$. -/
example : (Measure.pi fun _ : Fin 2 => volume.restrict (Set.Icc (0 : ℝ) 1)).real
    {u | ∀ z, z ≠ 0 → (twoThirds z).toReal ≠ 0 →
      u z ^ (twoThirds z).toReal⁻¹ < u 0 ^ (twoThirds 0).toReal⁻¹} = 2 / 3 := by
  have h0 : (twoThirds 0).toReal = 2 / 3 := by
    simp only [twoThirds, PMF.ofFintype_apply, Matrix.cons_val_zero]
    rw [ENNReal.toReal_ofReal (by norm_num)]
  have hne : (twoThirds 0).toReal ≠ 0 := by
    rw [h0]
    norm_num
  rw [← h0]
  exact (exponential_choice_law twoThirds).2 0 hne

/-- The series $H$ is $3/2$ at $2$ and $25/12$ at $4$. -/
example : ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (n + 1 + 2)) = 3 / 2 ∧
    ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (n + 1 + 4)) = 25 / 12 := by
  have h2 : ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (n + 1 + ((2 : ℕ) : ℝ))) = harmonic 2 :=
    (mean_score_bounds (uniform 0)).1 2
  have h4 : ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (n + 1 + ((4 : ℕ) : ℝ))) = harmonic 4 :=
    (mean_score_bounds (uniform 0)).1 4
  push_cast at h2 h4
  rw [h2, h4]
  constructor <;> norm_num [harmonic, Finset.sum_range_succ]

/-- For the uniform law on $n + 1$ tokens, the mean score of the watermarked token is the harmonic
number $H_{n+1}$: $3/2$ for two tokens and $25/12$ for $4$ tokens. -/
example (n : ℕ) :
    ∑ y, (uniform n y).toReal *
      ∑' m : ℕ, (1 / ((m : ℝ) + 1) - 1 / (m + 1 + (uniform n y).toReal⁻¹)) =
        harmonic (n + 1) := by
  have h := ((mean_score_bounds (uniform n)).2.2.2.2).2 fun y _ => by
    beta_reduce
    rw [uniform_toReal, card_uniform]
  rw [card_uniform] at h
  exact h

/-- The harmonic numbers $H_2$ and $H_4$ are $3/2$ and $25/12$: by the previous example, the mean
scores of a fair choice between two tokens and of the uniform law on $4$ tokens. -/
example : (harmonic 2 : ℝ) = 3 / 2 ∧ (harmonic 4 : ℝ) = 25 / 12 := by
  constructor <;> norm_num [harmonic, Finset.sum_range_succ]

/-- A certain next token has mean score $1$. -/
example : ∑ y, (PMF.pure (0 : Fin 4) y).toReal *
    ∑' m : ℕ, (1 / ((m : ℝ) + 1) - 1 / (m + 1 + (PMF.pure (0 : Fin 4) y).toReal⁻¹)) = 1 :=
  ((mean_score_bounds (PMF.pure (0 : Fin 4))).2.2.2.1).2 ⟨0, PMF.pure_apply_self _⟩

/-- For an unmarked text, the score of a token exceeds $1$ with probability $e^{-1}$. -/
example {T : ℕ} (y : Fin T → Fin 4) (t : Fin T) :
    (Measure.pi fun _ : Fin T =>
      Measure.pi fun _ : Fin 4 => volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {ω | 1 < -Real.log (1 - ω t (y t))} = Real.exp (-1) :=
  (scores_of_unmarked y).2.1 t 1 zero_le_one

/-- For an unmarked text of $50$ tokens, the total score is at least $75$ with probability at most
$(3/2)^{50} e^{-25}$. -/
example (y : Fin 50 → Fin 4) :
    (Measure.pi fun _ : Fin 50 =>
      Measure.pi fun _ : Fin 4 => volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {ω | 75 ≤ ∑ t, -Real.log (1 - ω t (y t))} ≤ (3 / 2) ^ 50 * Real.exp (-25) := by
  have h := (scores_of_unmarked y).2.2 75 (by norm_num) (by norm_num)
  refine h.trans_eq ?_
  norm_num

end CSLibExtTest.MachineLearning.Sampling.DistortionFreeWatermark
