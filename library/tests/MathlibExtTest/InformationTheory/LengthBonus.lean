/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.LengthBonus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the length bonus

* Without a bonus: the reference with the ending probability `1/2` has mean length `1`.
* A reference that ends the answer with probability `1/2` at each step, with mean length `1`, and
  the bonus `b = log (3/2)` per token at `β = 1`: the best law ends with probability `1/4` at each
  step, of mean length `3` and value `log 2`.
* The threshold case `b = log 2`: the objective is unbounded.
* The numbers of a reference with mean length `99` (stopping probability `1/100`) and a bonus
  `1/100` per token: the ratio `(1 - p) e^{b/β}` is below `1` at `β = 2` and not at `β = 9/10`.
* A constant reward: the tilted law is the reference, of value the constant.
-/

open MeasureTheory ProbabilityTheory InformationTheory Real
open MathlibExt.InformationTheory.LengthBonus

namespace MathlibExtTest.InformationTheory.LengthBonus

-- The stopping probabilities `1/2` and `1/4`.
private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

private theorem half_ne_zero : half ≠ 0 := fun h ↦ by
  have := congrArg Subtype.val h
  simp [half] at this

private theorem quarter_ne_zero : quarter ≠ 0 := fun h ↦ by
  have := congrArg Subtype.val h
  simp [quarter] at this

-- Without a bonus, item 1 applies with `p' = p`: the mean length is `1`.
example : ∫ n, (n : ℝ) ∂geometricMeasure half = 1 := by
  have h := (geometric_length_bonus half_ne_zero 0 one_pos).1 half half_ne_zero (by simp)
  rw [h.1]
  simp [half]
  norm_num

-- With the bonus `log (3/2)` at `β = 1` the best law stops with probability `1/4`: mean length `3`
-- and value `log 2`.
example :
    let V : Measure ℕ → ℝ := fun μ ↦
      log (3 / 2) * ∫ n, (n : ℝ) ∂μ - 1 * (klDiv μ (geometricMeasure half)).toReal
    ∫ n, (n : ℝ) ∂geometricMeasure quarter = 3 ∧ V (geometricMeasure quarter) = log 2 ∧
      ∀ μ : Measure ℕ, IsProbabilityMeasure μ → klDiv μ (geometricMeasure half) ≠ ⊤ →
        Integrable (fun n : ℕ ↦ (n : ℝ)) μ → V μ ≤ log 2 := by
  intro V
  have h := (geometric_length_bonus half_ne_zero (log (3 / 2)) one_pos).1 quarter quarter_ne_zero
    (by rw [div_one, exp_log (by norm_num)]; simp [half, quarter]; norm_num)
  obtain ⟨hmean, -, hval, hbest⟩ := h
  have hval' : V (geometricMeasure quarter) = log 2 := by
    rw [show V (geometricMeasure quarter) = 1 * log (half / quarter) from hval]
    simp [half, quarter]
    norm_num
  refine ⟨?_, hval', fun μ hμ hKL hn ↦ ?_⟩
  · rw [hmean]
    simp [quarter]
    norm_num
  · rw [← hval']
    exact (hbest μ hμ hKL hn).1

-- At the threshold `b = log 2` the objective is unbounded.
example (M : ℝ) : ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
    klDiv μ (geometricMeasure half) ≠ ⊤ ∧ Integrable (fun n : ℕ ↦ (n : ℝ)) μ ∧
    M < log 2 * ∫ n, (n : ℝ) ∂μ - 1 * (klDiv μ (geometricMeasure half)).toReal := by
  refine (geometric_length_bonus half_ne_zero (log 2) one_pos).2 ?_ M
  rw [div_one, exp_log (by norm_num)]
  simp [half]
  norm_num

-- Mean length `99` and a bonus `1/100` per token: the ratio is below `1` at `β = 2`, not at
-- `β = 9/10`.
example :
    (1 - 1 / 100) * exp ((1 / 100) / 2) < (1 : ℝ) ∧
      ¬ (1 - 1 / 100) * exp ((1 / 100) / (9 / 10)) < (1 : ℝ) := by
  have h := (tendsto_mean_length (p := 1 / 100) (b := 1 / 100) (by norm_num) (by norm_num)
    (by norm_num)).2.1
  have hlog : log (1 / (1 - 1 / 100) : ℝ) = log (100 / 99) := by norm_num
  have hlo : (1 : ℝ) / 100 ≤ log (100 / 99) := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 100 / 99)
    norm_num at this ⊢
    linarith
  have hhi : log (100 / 99 : ℝ) ≤ 1 / 99 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)
    linarith
  have hpos : 0 < log (100 / 99 : ℝ) := by linarith
  refine ⟨(h 2 (by norm_num)).2 ?_, fun hlt ↦ ?_⟩
  · rw [hlog, div_lt_iff₀ hpos]
    linarith
  · have := (h (9 / 10) (by norm_num)).1 hlt
    rw [hlog, div_lt_iff₀ hpos] at this
    linarith

-- A constant reward: the tilted law is the reference, and its value is the constant.
example {α : Type*} {mα : MeasurableSpace α} (ν : Measure α) [IsProbabilityMeasure ν] (c : ℝ) :
    (ν.tilted fun _ ↦ c / 1) = ν ∧
      ∫ _, c ∂(ν.tilted fun _ ↦ c / 1) - 1 * (klDiv (ν.tilted fun _ ↦ c / 1) ν).toReal = c := by
  have h := (gibbs_value ν (fun _ ↦ c) one_pos).2.1 (integrable_const _) (integrable_const _)
  refine ⟨tilted_const ν _, ?_⟩
  have h2 := h.2.1
  dsimp only at h2
  rw [h2]
  simp

end MathlibExtTest.InformationTheory.LengthBonus
