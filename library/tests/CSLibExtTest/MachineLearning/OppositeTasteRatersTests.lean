/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.OppositeTasteRaters
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# Tests for two groups of raters with opposite tastes and one Bradley–Terry reward

* Weights $3/4$ and $1/4$, gaps $\log 2$ and $-\log 9$: the pooled preference is $21/40$, the fitted
  reward difference $\log(21/19)$ is positive and the mean utility gap $(3 \log 2 - \log 9)/4$ is
  negative.
* Opposite tastes with $l = 3$ and $w = 2/3$: the gap $\log 4$ gives the pooled preference $7/13$
  and the gap $\log 2$ gives $13/27$.
* For $l = 3$ and $w = 2/3$ the pooled preference is $1/2$ at the gap $2 \log \varphi$, and for a
  gap $d > 0$ the fit prefers the first answer exactly when $d > 2 \log \varphi$.
* With $w = 9/10$ and $d_A = \log 2$, no second group reverses the fit.

Every hypothesis is proved.
-/

namespace CSLibExtTest.OppositeTasteRaters

open Real Set
open Cslib.MachineLearning.OppositeTasteRaters

-- The logistic function at a logarithm.
private lemma sigmoid_log {a : ℝ} (ha : 0 < a) : sigmoid (log a) = a / (1 + a) := by
  rw [sigmoid_def, exp_neg, exp_log ha]
  field_simp
  ring

-- The logistic function at minus a logarithm.
private lemma sigmoid_neg_log {a : ℝ} (ha : 0 < a) : sigmoid (-log a) = 1 / (1 + a) := by
  rw [sigmoid_def, neg_neg, exp_log ha, one_div]

/-- Weights $3/4$ and $1/4$ and gaps $\log 2$ and $-\log 9$: the pooled preference $21/40$ and the
fitted reward difference $\log(21/19) > 0$ prefer the first answer, while the mean utility gap is
negative. -/
example : 3 / 4 * sigmoid (log 2) + (1 - 3 / 4) * sigmoid (-log 9) = 21 / 40 ∧
    0 < log ((21 / 40) / (1 - 21 / 40)) ∧ 3 / 4 * log 2 + (1 - 3 / 4) * (-log 9) < 0 := by
  rw [sigmoid_log (by norm_num), sigmoid_neg_log (by norm_num)]
  refine ⟨by norm_num, log_pos (by norm_num), ?_⟩
  have h : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
    norm_num
  have h23 : 3 * log 2 < 2 * log 3 := by
    rw [← log_rpow (by norm_num), ← log_rpow (by norm_num)]
    exact log_lt_log (by positivity) (by norm_num)
  rw [h]
  linarith

/-- Opposite tastes with $l = 3$ and $w = 2/3$: the gap $\log 4$ gives the pooled preference $7/13$,
and the gap $\log 2$ gives $13/27$. -/
example : 2 / 3 * sigmoid (log 4) + (1 - 2 / 3) * sigmoid (-(3 * log 4)) = 7 / 13 ∧
    2 / 3 * sigmoid (log 2) + (1 - 2 / 3) * sigmoid (-(3 * log 2)) = 13 / 27 := by
  rw [show 3 * log 4 = log (4 ^ 3) by rw [log_pow]; norm_num,
    show 3 * log 2 = log (2 ^ 3) by rw [log_pow]; norm_num, sigmoid_log (by norm_num),
    sigmoid_neg_log (by norm_num), sigmoid_log (by norm_num), sigmoid_neg_log (by norm_num)]
  constructor <;> norm_num

-- At the gap `2 log φ` the pooled preference is one half.
private lemma pooled_golden :
    2 / 3 * sigmoid (2 * log goldenRatio) +
      (1 - 2 / 3) * sigmoid (-(3 * (2 * log goldenRatio))) = 1 / 2 := by
  have hφ := goldenRatio_pos
  have hsq := goldenRatio_sq
  have h2 : 2 * log goldenRatio = log (goldenRatio ^ 2) := by
    rw [log_pow, Nat.cast_ofNat]
  have h3 : 3 * log (goldenRatio ^ 2) = log ((goldenRatio ^ 2) ^ 3) := by
    rw [log_pow (goldenRatio ^ 2) 3, Nat.cast_ofNat]
  rw [h2, h3, sigmoid_log (by positivity), sigmoid_neg_log (by positivity)]
  generalize goldenRatio = φ at hφ hsq ⊢
  have h6 : (φ ^ 2) ^ 3 = 8 * φ + 5 := by
    rw [hsq]
    nlinarith [hsq]
  rw [h6, hsq]
  have h1 : (0 : ℝ) < 1 + (φ + 1) := by linarith
  have h2' : (0 : ℝ) < 1 + (8 * φ + 5) := by linarith
  field_simp
  nlinarith [hsq]

/-- Opposite tastes with $l = 3$ and $w = 2/3$: for a gap $d > 0$ the fit prefers the first answer
exactly when $d > 2 \log \varphi$, while the mean utility prefers the second. -/
example : ∀ d, 0 < d →
    (1 / 2 < 2 / 3 * sigmoid d + (1 - 2 / 3) * sigmoid (-(3 * d)) ↔ 2 * log goldenRatio < d) ∧
      2 / 3 * d + (1 - 2 / 3) * (-(3 * d)) < 0 := by
  obtain ⟨d₀, hd₀, -, h⟩ := opposite_tastes_threshold (w := 2 / 3) (l := 3) (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  have hg : 0 < 2 * log goldenRatio := by
    have := log_pos one_lt_goldenRatio
    linarith
  have heq : d₀ = 2 * log goldenRatio := by
    rcases lt_trichotomy d₀ (2 * log goldenRatio) with hlt | heq | hgt
    · have := ((h _ hg).1).2 hlt
      rw [pooled_golden] at this
      exact absurd this (lt_irrefl _)
    · exact heq
    · have := ((h _ hg).2.1).2 hgt
      rw [pooled_golden] at this
      exact absurd this (lt_irrefl _)
  intro d hd
  obtain ⟨h1, -, h3⟩ := h d hd
  exact ⟨heq ▸ h1, h3⟩

/-- With $w = 9/10$ and $d_A = \log 2$, so that $w\,\sigma(d_A) = 3/5$, the fit prefers the first
answer whatever the gap of the second group. -/
example (dB : ℝ) : 1 / 2 < 9 / 10 * sigmoid (log 2) + (1 - 9 / 10) * sigmoid dB :=
  (intensity_cap ⟨by norm_num, by norm_num⟩ (log 2)).1
    (by rw [sigmoid_log (by norm_num)]; norm_num) dB

end CSLibExtTest.OppositeTasteRaters
