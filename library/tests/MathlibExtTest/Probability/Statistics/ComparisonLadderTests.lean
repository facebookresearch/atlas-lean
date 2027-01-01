/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.ComparisonLadder
import MathlibExt.Probability.Statistics.Measurement.ItemInformation

/-!
# Tests for comparison ladders

* The information $\sigma(\Delta)(1 - \sigma(\Delta))$ of one comparison is the Fisher information
  of one item of the two-parameter logistic model with discrimination $1$ and difficulty $0$, and
  the sum of one rung is its inverse divided by the number of comparisons.
* Exact values with $\cosh(\log 2) = 5/4$ and $\cosh(\log 3) = 5/3$: for $\Delta = 4\log 2$ the
  direct comparison has the sum $(17/4)^2/m$ and two equal rungs $25/m$, so the direct one is
  better; for $\Delta = 4\log 3$ they have $(82/9)^2/m$ and $(20/3)^2/m$, so the ladder is better.
  Hence $\log 2 \le \mathrm{arcosh}((1 + \sqrt 3)/2) < \log 3$.
* $\Delta = 0$: the direct comparison has the sum $4/m$, two rungs $16/m$.
* Negative steps: the rungs $2\log 2$ and $-2\log 2$ have the sum $25/m$, far above the direct
  comparison of the difference $0$.
* One rung: the first two bounds equal the sum, and the best allocation is all comparisons.
* No difference: one rung of size $0$ suffices, with the sum at most $4\cosh(1)^2/m$.

Every hypothesis is proved.
-/

open Real Finset MathlibExt.Probability.Statistics.ComparisonLadder
open MathlibExt.Probability.Statistics.FisherInformation (fisherInformation)
open MathlibExt.Probability.Statistics.Measurement (twoPLPMF vector_fisherInformation_twoPL)

namespace MathlibExtTest.Probability.Statistics.ComparisonLadder

/-! ### The information of one comparison -/

-- The information of a comparison is the Fisher information of one logistic item, and one rung of
-- `m` comparisons has the sum `1 / (m I)`.
example (Δ m : ℝ) :
    fisherInformation MeasureTheory.Measure.count
        (fun t Y => (twoPLPMF (fun _ : Unit => (1 : ℝ)) (fun _ => 0) t Y).toReal) Δ =
      sigmoid Δ * (1 - sigmoid Δ) ∧
    ladderVariance ![Δ] ![m] = 1 / (m * (sigmoid Δ * (1 - sigmoid Δ))) := by
  obtain ⟨h1, h2, -⟩ := vector_fisherInformation_twoPL (fun _ : Unit => (1 : ℝ)) (fun _ => 0) Δ
  refine ⟨?_, by simp [ladderVariance]⟩
  rw [← h2, h1]
  simp

/-! ### Exact values -/

private theorem cosh_log_two : cosh (log 2) = 5 / 4 := by
  rw [cosh_log (by norm_num)]; norm_num

private theorem cosh_two_log_two : cosh (2 * log 2) = 17 / 8 := by
  rw [show 2 * log 2 = log (2 ^ 2) by rw [log_pow]; norm_num, cosh_log (by norm_num)]; norm_num

private theorem cosh_log_three : cosh (log 3) = 5 / 3 := by
  rw [cosh_log (by norm_num)]; norm_num

private theorem cosh_two_log_three : cosh (2 * log 3) = 41 / 9 := by
  rw [show 2 * log 3 = log (3 ^ 2) by rw [log_pow]; norm_num, cosh_log (by norm_num)]; norm_num

-- The sums of the direct comparison and of two equal rungs.
private theorem direct_eq (Δ m : ℝ) : ladderVariance ![Δ] ![m] = (2 * cosh (Δ / 2)) ^ 2 / m := by
  rw [(ladderVariance_ge ![Δ] ![m]).1]
  simp

private theorem two_eq (Δ m : ℝ) :
    ladderVariance ![Δ / 2, Δ / 2] ![m / 2, m / 2] = (2 * 2 * cosh (Δ / 4)) ^ 2 / m := by
  have h := (ladderVariance_ge (fun _ : Fin 2 => (0 : ℝ)) (fun _ => (1 : ℝ))).2.2.2 Δ m
  have e : (![Δ / 2, Δ / 2] : Fin 2 → ℝ) = fun _ => Δ / ((2 : ℕ) : ℝ) := by
    ext i; fin_cases i <;> simp
  have e' : (![m / 2, m / 2] : Fin 2 → ℝ) = fun _ => m / ((2 : ℕ) : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [e, e', h]
  norm_num

-- For `Δ = 4 log 2` the direct comparison is better: `(17/4)²/m` against `25/m`.
example {m : ℝ} (hm : 0 < m) :
    ladderVariance ![4 * log 2] ![m] = (17 / 4) ^ 2 / m ∧
    ladderVariance ![4 * log 2 / 2, 4 * log 2 / 2] ![m / 2, m / 2] = 25 / m ∧
    ladderVariance ![4 * log 2] ![m] <
      ladderVariance ![4 * log 2 / 2, 4 * log 2 / 2] ![m / 2, m / 2] := by
  have h1 : ladderVariance ![4 * log 2] ![m] = (17 / 4) ^ 2 / m := by
    rw [direct_eq, show 4 * log 2 / 2 = 2 * log 2 by ring, cosh_two_log_two]; norm_num
  have h2 : ladderVariance ![4 * log 2 / 2, 4 * log 2 / 2] ![m / 2, m / 2] = 25 / m := by
    rw [two_eq, show 4 * log 2 / 4 = log 2 by ring, cosh_log_two]; norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, div_lt_div_iff_of_pos_right hm]
  norm_num

-- For `Δ = 4 log 3` the ladder is better: `(20/3)²/m` against `(82/9)²/m`.
example (m : ℝ) :
    ladderVariance ![4 * log 3 / 2, 4 * log 3 / 2] ![m / 2, m / 2] = (20 / 3) ^ 2 / m ∧
    ladderVariance ![4 * log 3] ![m] = (82 / 9) ^ 2 / m := by
  constructor
  · rw [two_eq, show 4 * log 3 / 4 = log 3 by ring, cosh_log_three]; norm_num
  · rw [direct_eq, show 4 * log 3 / 2 = 2 * log 3 by ring, cosh_two_log_three]; norm_num

-- The threshold lies between `4 log 2` and `4 log 3`.
example : log 2 ≤ arcosh ((1 + √3) / 2) ∧ arcosh ((1 + √3) / 2) < log 3 := by
  have h2 : ¬ (ladderVariance ![4 * log 2 / 2, 4 * log 2 / 2] ![1 / 2, 1 / 2] <
      ladderVariance ![4 * log 2] ![1]) := by
    rw [two_eq, direct_eq, show 4 * log 2 / 4 = log 2 by ring,
      show 4 * log 2 / 2 = 2 * log 2 by ring, cosh_log_two, cosh_two_log_two]
    norm_num
  have h3 : ladderVariance ![4 * log 3 / 2, 4 * log 3 / 2] ![1 / 2, 1 / 2] <
      ladderVariance ![4 * log 3] ![1] := by
    rw [two_eq, direct_eq, show 4 * log 3 / 4 = log 3 by ring,
      show 4 * log 3 / 2 = 2 * log 3 by ring, cosh_log_three, cosh_two_log_three]
    norm_num
  rw [two_rungs_lt_direct_iff one_pos] at h2 h3
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  rw [abs_of_pos (by positivity)] at h2 h3
  constructor <;> linarith

/-! ### No difference, negative steps and one rung -/

-- With `Δ = 0` the direct comparison has the sum `4/m` and two rungs `16/m`.
example (m : ℝ) :
    ladderVariance ![0] ![m] = 4 / m ∧ ladderVariance ![0 / 2, 0 / 2] ![m / 2, m / 2] = 16 / m := by
  constructor
  · rw [direct_eq]; norm_num
  · rw [two_eq]; norm_num

-- Rungs `2 log 2` and `-2 log 2` with `m/2` comparisons each: the sum is `25/m`, the best
-- allocation for them, and the bound `2 Δ²/m` is `0`.
example {m : ℝ} (hm : 0 < m) :
    ladderVariance ![2 * log 2, -(2 * log 2)] ![m / 2, m / 2] = 25 / m ∧
    2 * (∑ i, (![2 * log 2, -(2 * log 2)] : Fin 2 → ℝ) i) ^ 2 / ∑ i, (![m / 2, m / 2] : Fin 2 → ℝ) i
      = 0 := by
  obtain ⟨h1, h2⟩ := ladderVariance_ge ![2 * log 2, -(2 * log 2)] ![m / 2, m / 2]
  obtain ⟨-, hiff⟩ := h2.1 (fun i => by fin_cases i <;> simp [hm])
  have hc : cosh (-(2 * log 2) / 2) = 5 / 4 := by
    rw [show -(2 * log 2) / 2 = -log 2 by ring, cosh_neg, cosh_log_two]
  have hopt := hiff.2 (fun i => by
    fin_cases i <;> simp [Fin.sum_univ_two, hc, cosh_log_two] <;> ring)
  refine ⟨?_, by simp [Fin.sum_univ_two]⟩
  rw [hopt]
  simp [Fin.sum_univ_two, hc, cosh_log_two]
  ring

-- One rung: the sum is `(2 cosh (Δ/2))²/m`, which is each of the first two bounds.
example (Δ : ℝ) {m : ℝ} (hm : 0 < m) :
    ladderVariance ![Δ] ![m] =
      (∑ i, 2 * cosh ((![Δ] : Fin 1 → ℝ) i / 2)) ^ 2 / ∑ i, (![m] : Fin 1 → ℝ) i ∧
    (2 * (1 : ℕ) * cosh ((∑ i, (![Δ] : Fin 1 → ℝ) i) / (2 * (1 : ℕ)))) ^ 2 /
        ∑ i, (![m] : Fin 1 → ℝ) i = ladderVariance ![Δ] ![m] := by
  obtain ⟨-, h2, -, -⟩ := ladderVariance_ge ![Δ] ![m]
  obtain ⟨-, hiff⟩ := h2 (fun i => by fin_cases i; simpa using hm)
  refine ⟨hiff.2 (fun i => by fin_cases i; simp [(cosh_pos _).ne']), ?_⟩
  rw [direct_eq]
  simp

/-! ### Short rungs -/

-- For `Δ = 0` one rung suffices, and its sum is at most `4 cosh(1)²/m`.
example {m : ℝ} (hm : 0 ≤ m) :
    ladderVariance (fun _ : Fin (max 1 ⌈|(0 : ℝ)| / 2⌉₊) => 0 / (max 1 ⌈|(0 : ℝ)| / 2⌉₊ : ℕ))
        (fun _ => m / (max 1 ⌈|(0 : ℝ)| / 2⌉₊ : ℕ)) ≤ cosh 1 ^ 2 * (|(0 : ℝ)| + 2) ^ 2 / m := by
  obtain ⟨-, h⟩ := direct_vs_short_rungs 0 m
  obtain ⟨-, h1, h2⟩ := h hm
  exact h1.trans h2

end MathlibExtTest.Probability.Statistics.ComparisonLadder
