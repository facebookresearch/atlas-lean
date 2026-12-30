/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MajorityLabels

/-!
# Tests for majority labels

Equal rewards; a difference of $\log 2$, with label odds $20/7$; three answers with rewards $0$,
$\log 2$ and $2\log 2$, with $(20/7)^2 < 112/13$ and no fitted reward; the slopes at $0$ and at
infinity, and the bounds at $\Delta = 1$ and $\Delta = -1$; the fit of one pair with $\beta = 1$;
and the share of three votes. Every hypothesis is proved.
-/

open MathlibExt.Probability.MajorityLabels Real Finset Filter Topology

namespace MajorityLabelsTests

/-! ### Equal rewards -/

-- With equal rewards the majority label is a fair coin and its log-odds are `0`.
example : majorityThree (sigmoid 0) = 1 / 2 ∧ labelLogOdds 0 = 0 := by
  obtain ⟨h1, -, h3, -⟩ := labelLogOdds_eq
  refine ⟨?_, ?_⟩
  · rw [(h1 _).1, sigmoid_zero]
    norm_num
  · rw [h3, exp_zero]
    norm_num

/-! ### A difference of `log 2` -/

-- For `e^Δ = 2` a single rater is right with probability `2/3`, the majority label with
-- probability `20/27`, and the label odds are `20/7`, more than the odds `2` of one rater.
example : majorityThree (2 / 3) = 20 / 27 ∧
    majorityThree (sigmoid (log 2)) / majorityThree (sigmoid (-log 2)) = 20 / 7 := by
  obtain ⟨h1, h2, -⟩ := labelLogOdds_eq
  refine ⟨?_, ?_⟩
  · rw [(h1 _).1]
    norm_num
  · rw [h2, exp_log (by norm_num)]
    norm_num

/-! ### Three answers with rewards `0`, `log 2` and `2 log 2` -/

-- The label odds are `20/7` for each step and `112/13` for the two extremes, more than
-- `(20/7)^2 = 400/49`: no reward function gives these three labels in the logistic form.
example : majorityThree (sigmoid (2 * log 2)) / majorityThree (sigmoid (-(2 * log 2))) =
      112 / 13 ∧
    (20 / 7 : ℝ) ^ 2 < 112 / 13 ∧
    ¬ ∃ r' : Fin 3 → ℝ,
      sigmoid (r' 1 - r' 0) = majorityThree (sigmoid (log 2 - 0)) ∧
      sigmoid (r' 2 - r' 1) = majorityThree (sigmoid (2 * log 2 - log 2)) ∧
      sigmoid (r' 2 - r' 0) = majorityThree (sigmoid (2 * log 2 - 0)) := by
  obtain ⟨-, h2, -⟩ := labelLogOdds_eq
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  refine ⟨?_, by norm_num, ?_⟩
  · rw [h2, show 2 * log 2 = log 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring, exp_log (by norm_num)]
    norm_num
  · have h := (labelLogOdds_add).2.2 (Y := Fin 3) ![0, log 2, 2 * log 2] 0 1 2
      (by simp [hl]) (by simp; linarith)
    simpa using h

/-! ### The slopes at `0` and at infinity -/

-- The ratio `L(Δ)/Δ` tends to `3/2` as `Δ → 0` and to `2` as `Δ → ∞`, and lies strictly between
-- them for `Δ = 1` and for `Δ = -1`.
example : Tendsto (fun Δ => labelLogOdds Δ / Δ) (𝓝[≠] 0) (𝓝 (3 / 2)) ∧
    Tendsto (fun Δ => labelLogOdds Δ / Δ) atTop (𝓝 2) ∧
    3 / 2 < labelLogOdds 1 ∧ labelLogOdds 1 < 2 ∧
    3 / 2 < labelLogOdds (-1) / (-1) ∧ labelLogOdds (-1) / (-1) < 2 := by
  obtain ⟨-, -, -, -, -, -, h7, h8, h9⟩ := labelLogOdds_eq
  obtain ⟨-, -, -, h4, -⟩ := pairwise_fit (-1)
  have := h7 1 one_pos
  norm_num at this
  exact ⟨h8, h9, this.1, this.2, h4 (by norm_num)⟩

/-! ### Fitting one pair -/

-- For the difference `log 2` the fitted difference is `log (20/7)`, and a penalty `β = 1` acts on
-- the true difference like a penalty between `1/2` and `2/3`.
example : labelLogOdds (log 2) = log (20 / 7) ∧
    1 / 2 < 1 * log 2 / labelLogOdds (log 2) ∧ 1 * log 2 / labelLogOdds (log 2) < 2 * 1 / 3 := by
  obtain ⟨-, h2, -⟩ := labelLogOdds_eq
  obtain ⟨-, -, -, -, h5⟩ := pairwise_fit (log 2)
  have hl : log (2 : ℝ) ≠ 0 := (log_pos (by norm_num)).ne'
  obtain ⟨-, h6, h7⟩ := h5 1 hl one_pos
  refine ⟨?_, h6, h7⟩
  rw [labelLogOdds, h2, exp_log (by norm_num)]
  norm_num

/-! ### The share of votes -/

-- The mean share of three independent votes for the first answer is the probability of one vote,
-- `σ(Δ)` for every difference `Δ`.
example (Δ : ℝ) : ∑ v : Fin 3 → Bool, voteLaw (sigmoid Δ) v *
    ((univ.filter fun i => v i = true).card / 3 : ℝ) = sigmoid Δ := by
  have := vote_share_mean (k := 3) (by norm_num) (sigmoid Δ)
  push_cast at this
  exact this

end MajorityLabelsTests
