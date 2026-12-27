/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.ChoiceFromLogs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Choosing one option from old logs: examples

* Three options of means `0.9`, `0.69`, `0.14`, averages `0.8`, `0.81`, `0.54` and widths `0.1`,
  `0.12`, `0.4`: the greedy choice takes the second option and loses `0.21` (bound `0.22`), the
  optimistic choice takes the third and loses `0.76` (bound `0.8`), and the pessimistic choice takes
  the first, the best one.
* Equal widths on any set: the averages minus the widths and the averages have the same maximizers.
* A width `0` for the compared option: the pessimistic choice loses nothing against it.
* Widths `1/10` and `1/2`: a unique pessimistic choice loses more than `0.19` against the first.
* One option with one fair-coin score (`K = 1`): its average is within the width
  `√(log 4 / 2)` with probability at least `1/2`.
* Independent fair coins: with `3` coins (`K = 4`) every greedy choice takes a coin with probability
  `7/8`; with no coin (`K = 1`) with probability `0`.
* For `K = 100` and `δ = 1/10`, the width of one score exceeds that of `100` scores by more than
  `1/4`, so every pessimistic choice takes the good option.
-/

namespace CSLibExtTest.ChoiceFromLogs

open Cslib.MachineLearning.Bandit.ChoiceFromLogs MeasureTheory ProbabilityTheory Real

/-! ### Three options -/

/-- The means of the three options. -/
@[nolint docBlame]
noncomputable def means : Fin 3 → ℝ := ![9 / 10, 69 / 100, 14 / 100]

/-- The averages of the three options. -/
@[nolint docBlame]
noncomputable def avgs : Fin 3 → ℝ := ![8 / 10, 81 / 100, 54 / 100]

/-- The widths of the three options. -/
@[nolint docBlame]
noncomputable def widths : Fin 3 → ℝ := ![1 / 10, 12 / 100, 4 / 10]

-- The averages are within their widths; the greedy choice is only option `1`, the optimistic
-- choice only option `2` and the pessimistic choice only option `0`; the greedy loss is `0.21`
-- against the bound `0.22` and the optimistic loss `0.76` against the bound `0.8`.
example : (∀ k, |avgs k - means k| ≤ widths k) ∧
    (∀ k, k ≠ 1 → avgs k < avgs 1) ∧ (∀ k, k ≠ 2 → avgs k + widths k < avgs 2 + widths 2) ∧
    (∀ k, k ≠ 0 → avgs k - widths k < avgs 0 - widths 0) ∧
    means 0 - means 1 = 21 / 100 ∧ widths 0 + widths 1 = 22 / 100 ∧
    means 0 - means 2 = 76 / 100 ∧ 2 * widths 2 = 8 / 10 := by
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (fin_cases k <;> norm_num [means, avgs, widths, abs_le] at *)
  | norm_num [means, avgs, widths]

-- The greedy and the optimistic losses stay within the bounds of the three choices.
example : means 0 - widths 0 - widths 1 ≤ means 1 ∧ means 0 - 2 * widths 2 ≤ means 2 := by
  have hlow : ∀ j, avgs j - widths j ≤ means j := fun j ↦ by
    fin_cases j <;> norm_num [means, avgs, widths]
  have hup : means 0 ≤ avgs 0 + widths 0 := by norm_num [means, avgs, widths]
  refine ⟨(choice_loss_bounds avgs means widths (hlow 1) hup).2.1 fun k ↦ ?_,
    (choice_loss_bounds avgs means widths (hlow 2) hup).2.2 fun k ↦ ?_⟩ <;>
  fin_cases k <;> norm_num [means, avgs, widths]

/-! ### Degenerate cases -/

-- With equal widths the averages minus the widths and the averages have the same maximizers.
example {ι : Type*} (m : ι → ℝ) (c : ℝ) (j : ι) :
    (∀ k, m k - c ≤ m j - c) ↔ ∀ k, m k ≤ m j := by
  simp

-- With width `0` for the compared option `i`, the pessimistic choice is at least as good as `i`.
example {ι : Type*} (m μ b : ι → ℝ) {i j : ι} (hlow : m j - b j ≤ μ j) (hup : μ i ≤ m i + b i)
    (hbi : b i = 0) (hj : ∀ k, m k - b k ≤ m j - b j) : μ i ≤ μ j := by
  have := (choice_loss_bounds m μ b hlow hup).1 hj
  rw [hbi] at this
  linarith

-- With widths `1/10` and `1/2`, a unique pessimistic choice of the second option loses more than
-- `0.19` against the first.
example : ∃ m μ : Fin 2 → ℝ, (∀ k, |m k - μ k| ≤ ![1 / 10, 1 / 2] k) ∧
    (∀ k, k ≠ 1 → m k - ![1 / 10, 1 / 2] k < m 1 - ![1 / 10, 1 / 2] 1) ∧
    19 / 100 < μ 0 - μ 1 := by
  obtain ⟨m, μ, h1, h2, h3⟩ := (choice_loss_bounds_sharp ![(1 : ℝ) / 10, 1 / 2]
    (fun k ↦ by fin_cases k <;> norm_num) (i := 0) (j := 1) (by decide)
    (ε := 1 / 100) (by norm_num)).1
  refine ⟨m, μ, h1, h2, ?_⟩
  norm_num at h3
  linarith

/-! ### One option with one score -/

-- One option with one fair-coin score: its average is within `√(log 4 / 2)` of `1/2` with
-- probability at least `1/2`.
example : 1 / 2 ≤ (uniformOn (Set.univ : Set Bool)).real
    {ω | |(if ω then (1 : ℝ) else 0) - 1 / 2| ≤ √(log 4 / 2)} := by
  have h := (pessimistic_choice_from_scores (P := uniformOn (Set.univ : Set Bool))
    (fun _ : Unit ↦ 1) (fun _ ↦ le_rfl) (fun _ _ ω ↦ if ω then (1 : ℝ) else 0)
    (fun _ ↦ iIndepFun.of_subsingleton) (fun _ _ ↦ (Measurable.of_discrete).aemeasurable)
    (fun _ _ ↦ Filter.Eventually.of_forall fun ω ↦ by cases ω <;> norm_num)
    (fun _ ↦ 1 / 2) (fun _ ↦ ?_) (δ := 1 / 2) (by norm_num)).1
  · refine le_trans (by norm_num) (h.trans (le_of_eq (congrArg _ (Set.ext fun ω ↦ ?_))))
    simp only [Set.mem_ofPred_eq, Fintype.card_unit, Finset.univ_unique, Finset.sum_singleton,
      Nat.cast_one, div_one, one_mul]
    norm_num
  · simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, one_mul]
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, measureReal_def,
      measureReal_def, uniformOn_univ, uniformOn_univ, Measure.count_singleton,
      Measure.count_singleton, Fintype.card_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, smul_eq_mul, mul_one, mul_zero, add_zero]
    norm_num [ENNReal.toReal_div]

/-! ### Coins -/

-- With `3` coins, that is `K = 4` options, every greedy choice takes a coin with probability
-- `7/8`.
example (J : (Fin 3 → Bool) → Option (Fin 3))
    (hJ : ∀ ω o, coinAverages ω o ≤ coinAverages ω (J ω)) :
    (uniformOn (Set.univ : Set (Fin 3 → Bool))).real {ω | J ω ≠ none} = 7 / 8 := by
  rw [((greedy_choice_can_fail 3).1 J hJ).1]
  norm_num

-- With no coin, that is `K = 1`, the greedy choice never takes a coin.
example (J : (Fin 0 → Bool) → Option (Fin 0))
    (hJ : ∀ ω o, coinAverages ω o ≤ coinAverages ω (J ω)) :
    (uniformOn (Set.univ : Set (Fin 0 → Bool))).real {ω | J ω ≠ none} = 0 := by
  rw [((greedy_choice_can_fail 0).1 J hJ).1]
  norm_num

-- For `K = 100` and `δ = 1/10`, the width of one score exceeds the width of `100` scores by
-- more than `1/4`, so every pessimistic choice among `99` coins takes the good option.
example (J : (Fin 99 → Bool) → Option (Fin 99))
    (hJ : ∀ ω o, coinAverages ω o -
        (if o = none then √(log (2 * 100 / (1 / 10)) / (2 * 100)) else
          √(log (2 * 100 / (1 / 10)) / (2 * 1))) ≤
      coinAverages ω (J ω) - (if J ω = none then √(log (2 * 100 / (1 / 10)) / (2 * 100)) else
          √(log (2 * 100 / (1 / 10)) / (2 * 1)))) (ω : Fin 99 → Bool) : J ω = none := by
  refine (greedy_choice_can_fail 99).2 _ _ ?_ J hJ ω
  -- the two widths are `w / 10` and `w` with `w = √(log 2000 / 2) > 1/2`
  have hlog : 1 < log (2 * 100 / (1 / 10) : ℝ) := by
    rw [lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_three
    norm_num
    linarith
  set L := log (2 * 100 / (1 / 10) : ℝ) with hL
  have h100 : √(L / (2 * 100)) = √(L / (2 * 1)) / 10 := by
    rw [show L / (2 * 100) = L / (2 * 1) / 10 ^ 2 by ring, Real.sqrt_div' _ (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hw : 1 / 2 < √(L / (2 * 1)) := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [h100]
  linarith

end CSLibExtTest.ChoiceFromLogs
