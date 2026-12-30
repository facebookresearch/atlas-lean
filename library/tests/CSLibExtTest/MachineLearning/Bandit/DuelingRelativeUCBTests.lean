/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.DuelingRelativeUCB

/-!
# Tests for relative upper confidence bounds

* Two arms, the winner beating the other arm with probability `3/4`, and `α = 2`: the expected
  regret of every champion rule is at most `16 ln n + 1/4`.
* Four arms, the winner beating each other arm with probability `3/4`, and `α = 2`: the expected
  regret is at most `144 ln n + 3/2`. Nothing is assumed on the comparisons among arms `1`, `2`
  and `3`, which may for instance form a cycle (arm `1` always beats arm `2`, arm `2` always beats
  arm `3` and arm `3` always beats arm `1`), and no preference between them enters the bound.
* Two arms as in the first test, with the champion kept while plausible: the last bad round has
  expectation at most `2`, and the regret is at most `16 ln n + 1/8 + (T + 128 ln 256) / 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace CSLibExtTest.MachineLearning.Bandit.DuelingRelativeUCB

open Cslib.MachineLearning.DuelingBandit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The largest gap when every arm other than `0` has gap `1/4`. -/
theorem sup'_gap (K : ℕ) [NeZero K] (h : ∃ j : Fin K, j ≠ 0) :
    univ.sup' ⟨0, mem_univ 0⟩ (fun j : Fin K => if j = 0 then (0 : ℝ) else 3 / 4 - 1 / 2) =
      1 / 4 := by
  refine le_antisymm (sup'_le _ _ fun j _ => by split_ifs <;> norm_num) ?_
  obtain ⟨j, hj⟩ := h
  refine le_trans (le_of_eq ?_) (le_sup' _ (mem_univ j))
  simp [hj]
  norm_num

/-- Two arms: the expected regret of every champion rule is at most `16 ln n + 1/4`. -/
example [IsProbabilityMeasure μ] (ξ : Fin 2 → ℕ → Ω → ℝ)
    (hξm : ∀ j, j ≠ 0 → ∀ r, Measurable (ξ j r))
    (hξ01 : ∀ j, j ≠ 0 → ∀ r, ∀ᵐ ω ∂μ, ξ j r ω ∈ Set.Icc (0 : ℝ) 1)
    (hξind : ∀ j, j ≠ 0 → iIndepFun (ξ j) μ)
    (hξmean : ∀ j, j ≠ 0 → ∀ r, ∫ ω, ξ j r ω ∂μ = 3 / 4)
    (c d : Ω → ℕ → Fin 2) (N : Ω → ℕ → Fin 2 → Fin 2 → ℕ) (w u : Ω → ℕ → Fin 2 → Fin 2 → ℝ)
    (hN1 : ∀ ω i j, N ω 1 i j = 0)
    (hN : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → N ω (t + 1) i j =
      N ω t i j + if (c ω t = i ∧ d ω t = j) ∨ (c ω t = j ∧ d ω t = i) then 1 else 0)
    (hwa : ∀ ω, ∀ t ≥ 1, ∀ j, j ≠ 0 → w ω t 0 j = ∑ r ∈ range (N ω t 0 j), ξ j r ω)
    (hw : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → w ω t i j + w ω t j i = N ω t i j)
    (hu : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → 0 < N ω t i j →
      u ω t i j = w ω t i j / N ω t i j + √(2 * Real.log t / N ω t i j))
    (hu0 : ∀ ω, ∀ t ≥ 1, ∀ j, j ≠ 0 → N ω t 0 j = 0 → 3 / 4 ≤ u ω t 0 j)
    (huii : ∀ ω, ∀ t ≥ 1, ∀ i, u ω t i i = 1 / 2)
    (hc : ∀ ω, ∀ t ≥ 1, (∃ k, ∀ j, 1 / 2 ≤ u ω t k j) → ∀ j, 1 / 2 ≤ u ω t (c ω t) j)
    (hd : ∀ ω, ∀ t ≥ 1, ∀ j, u ω t j (c ω t) ≤ u ω t (d ω t) (c ω t)) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Icc 1 n,
      ((if c ω t = 0 then 0 else 3 / 4 - 1 / 2) + (if d ω t = 0 then 0 else 3 / 4 - 1 / 2)) / 2)
      ∂μ ≤ ENNReal.ofReal (16 * Real.log n + 1 / 4) := by
  obtain ⟨-, -, hE⟩ := relativeUCB_regret_le (μ := μ) (0 : Fin 2) (fun _ => 3 / 4)
    (fun _ _ => by norm_num) (by norm_num : (1 : ℝ) < 2) ξ hξm hξ01 hξind hξmean c d N w u hN1 hN
    hwa hw hu hu0 huii hc hd
  refine (hE n).trans (le_of_eq ?_)
  congr 1
  beta_reduce
  rw [sup'_gap 2 ⟨1, by decide⟩]
  have h0 : Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Ioi (1 : Fin 2) = ∅ := by decide
  rw [Fin.sum_univ_two, h0, h1]
  simp
  ring

/-- Four arms, with any outcomes among the three other arms: the expected regret is at most
`144 ln n + 3/2`. -/
example [IsProbabilityMeasure μ] (ξ : Fin 4 → ℕ → Ω → ℝ)
    (hξm : ∀ j, j ≠ 0 → ∀ r, Measurable (ξ j r))
    (hξ01 : ∀ j, j ≠ 0 → ∀ r, ∀ᵐ ω ∂μ, ξ j r ω ∈ Set.Icc (0 : ℝ) 1)
    (hξind : ∀ j, j ≠ 0 → iIndepFun (ξ j) μ)
    (hξmean : ∀ j, j ≠ 0 → ∀ r, ∫ ω, ξ j r ω ∂μ = 3 / 4)
    (c d : Ω → ℕ → Fin 4) (N : Ω → ℕ → Fin 4 → Fin 4 → ℕ) (w u : Ω → ℕ → Fin 4 → Fin 4 → ℝ)
    (hN1 : ∀ ω i j, N ω 1 i j = 0)
    (hN : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → N ω (t + 1) i j =
      N ω t i j + if (c ω t = i ∧ d ω t = j) ∨ (c ω t = j ∧ d ω t = i) then 1 else 0)
    (hwa : ∀ ω, ∀ t ≥ 1, ∀ j, j ≠ 0 → w ω t 0 j = ∑ r ∈ range (N ω t 0 j), ξ j r ω)
    (hw : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → w ω t i j + w ω t j i = N ω t i j)
    (hu : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → 0 < N ω t i j →
      u ω t i j = w ω t i j / N ω t i j + √(2 * Real.log t / N ω t i j))
    (hu0 : ∀ ω, ∀ t ≥ 1, ∀ j, j ≠ 0 → N ω t 0 j = 0 → 3 / 4 ≤ u ω t 0 j)
    (huii : ∀ ω, ∀ t ≥ 1, ∀ i, u ω t i i = 1 / 2)
    (hc : ∀ ω, ∀ t ≥ 1, (∃ k, ∀ j, 1 / 2 ≤ u ω t k j) → ∀ j, 1 / 2 ≤ u ω t (c ω t) j)
    (hd : ∀ ω, ∀ t ≥ 1, ∀ j, u ω t j (c ω t) ≤ u ω t (d ω t) (c ω t)) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Icc 1 n,
      ((if c ω t = 0 then 0 else 3 / 4 - 1 / 2) + (if d ω t = 0 then 0 else 3 / 4 - 1 / 2)) / 2)
      ∂μ ≤ ENNReal.ofReal (144 * Real.log n + 3 / 2) := by
  obtain ⟨-, -, hE⟩ := relativeUCB_regret_le (μ := μ) (0 : Fin 4) (fun _ => 3 / 4)
    (fun _ _ => by norm_num) (by norm_num : (1 : ℝ) < 2) ξ hξm hξ01 hξind hξmean c d N w u hN1 hN
    hwa hw hu hu0 huii hc hd
  refine (hE n).trans (le_of_eq ?_)
  congr 1
  beta_reduce
  rw [sup'_gap 4 ⟨1, by decide⟩]
  have h0 : Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Ioi (3 : Fin 4) = ∅ := by decide
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  simp
  ring

/-- Two arms with the champion kept while plausible: the last bad round has expectation at
most `2`, and the regret is at most `16 ln n + 1/8 + (T + 128 ln 256) / 2` when it is finite. -/
example [IsProbabilityMeasure μ] (ξ : Fin 2 → ℕ → Ω → ℝ)
    (hξm : ∀ j, j ≠ 0 → ∀ r, Measurable (ξ j r))
    (hξ01 : ∀ j, j ≠ 0 → ∀ r, ∀ᵐ ω ∂μ, ξ j r ω ∈ Set.Icc (0 : ℝ) 1)
    (hξind : ∀ j, j ≠ 0 → iIndepFun (ξ j) μ)
    (hξmean : ∀ j, j ≠ 0 → ∀ r, ∫ ω, ξ j r ω ∂μ = 3 / 4)
    (c d : Ω → ℕ → Fin 2) (N : Ω → ℕ → Fin 2 → Fin 2 → ℕ) (w u : Ω → ℕ → Fin 2 → Fin 2 → ℝ)
    (hN1 : ∀ ω i j, N ω 1 i j = 0)
    (hN : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → N ω (t + 1) i j =
      N ω t i j + if (c ω t = i ∧ d ω t = j) ∨ (c ω t = j ∧ d ω t = i) then 1 else 0)
    (hwa : ∀ ω, ∀ t ≥ 1, ∀ j, j ≠ 0 → w ω t 0 j = ∑ r ∈ range (N ω t 0 j), ξ j r ω)
    (hw : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → w ω t i j + w ω t j i = N ω t i j)
    (hu : ∀ ω, ∀ t ≥ 1, ∀ i j, i ≠ j → 0 < N ω t i j →
      u ω t i j = w ω t i j / N ω t i j + √(2 * Real.log t / N ω t i j))
    (hu0 : ∀ ω, ∀ t ≥ 1, ∀ j, j ≠ 0 → N ω t 0 j = 0 → 3 / 4 ≤ u ω t 0 j)
    (huii : ∀ ω, ∀ t ≥ 1, ∀ i, u ω t i i = 1 / 2)
    (hc : ∀ ω, ∀ t ≥ 1, (∃ k, ∀ j, 1 / 2 ≤ u ω t k j) → ∀ j, 1 / 2 ≤ u ω t (c ω t) j)
    (hd : ∀ ω, ∀ t ≥ 1, ∀ j, u ω t j (c ω t) ≤ u ω t (d ω t) (c ω t))
    (hkeep : ∀ ω, ∀ t ≥ 1, (∀ j, 1 / 2 ≤ u ω (t + 1) (c ω t) j) → c ω (t + 1) = c ω t) :
    ∃ T : Ω → ℝ≥0∞, ∫⁻ ω, T ω ∂μ ≤ ENNReal.ofReal 2 ∧ ∀ ω, T ω ≠ ∞ → ∀ n,
      ∑ t ∈ Icc 1 n, ((if c ω t = 0 then 0 else 3 / 4 - 1 / 2) +
        (if d ω t = 0 then 0 else 3 / 4 - 1 / 2)) / 2 ≤
      16 * Real.log n + 1 / 8 + ((T ω).toReal + 128 * Real.log 256) / 2 := by
  obtain ⟨⟨-, -, hE⟩, hR⟩ := relativeUCB_keep_regret_le (μ := μ) (0 : Fin 2) (fun _ => 3 / 4)
    (fun _ _ => by norm_num) (by norm_num : (1 / 2 : ℝ) < 2) ξ hξm hξ01 hξind hξmean c d N w u
    hN1 hN hwa hw hu hu0 huii hc hd hkeep
  refine ⟨_, (hE (by norm_num)).trans (le_of_eq ?_), fun ω hT n => (hR ω hT n).trans
    (le_of_eq ?_)⟩
  · norm_num
  · rw [sup'_gap 2 ⟨1, by decide⟩]
    have h0 : Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Ioi (1 : Fin 2) = ∅ := by decide
    have he : univ.erase (0 : Fin 2) = {1} := by decide
    rw [Fin.sum_univ_two, h0, h1, he]
    norm_num
    ring

end CSLibExtTest.MachineLearning.Bandit.DuelingRelativeUCB
