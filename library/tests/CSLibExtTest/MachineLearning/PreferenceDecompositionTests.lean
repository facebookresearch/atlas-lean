/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PreferenceDecomposition
import Mathlib.Tactic

/-!
# Tests for the decomposition of a preference

* `rps_sym`, `winRate_rps_unif`, `rps_unif`: for rock, paper, scissors with the uniform law, every
  answer wins half of the time, the uniform law is a von Neumann winner, and the best reward has
  the error of a constant reward: it explains nothing.
* `winRate_rps_skew`, `rps_skew`: with the law `(1/2, 1/4, 1/4)` the win rates are
  `(1/2, 5/8, 3/8)`, so the best reward ranks paper above rock above scissors; their variance is
  `1/128`, the smallest error is `5/32 - 2/128 = 9/64`, and the law is not a von Neumann winner.
* `transitive_residual`: for the preference `1/2 + s(y) - s(y')` and every law, nothing is left:
  the residual is `1/2` everywhere, and the win rates are `s` up to a constant.
-/

open Finset MathlibExt.Probability.FiniteProbability
  Cslib.MachineLearning.PreferenceGame.Unregularized
  Cslib.MachineLearning.PreferenceDecomposition

namespace CSLibExtTest.MachineLearning.PreferenceDecomposition

/-! ### Laws on three answers -/

-- The law on three answers with the weights `m`.
noncomputable def law (m : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) : PMF (Fin 3) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (m i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i, h1, ENNReal.ofReal_one])

theorem law_apply (m : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) (i : Fin 3) :
    (law m h0 h1 i).toReal = m i := by
  simp [law, PMF.ofFintype_apply, ENNReal.toReal_ofReal (h0 i)]

theorem law_ne_zero (m : Fin 3 → ℝ) (h0 : ∀ i, 0 ≤ m i) (h1 : ∑ i, m i = 1) (i : Fin 3)
    (hi : 0 < m i) : law m h0 h1 i ≠ 0 := by
  intro h
  have := law_apply m h0 h1 i
  rw [h, ENNReal.toReal_zero] at this
  linarith

-- The uniform law.
noncomputable def unif : PMF (Fin 3) :=
  law ![1 / 3, 1 / 3, 1 / 3] (by intro i; fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

-- The law `(1/2, 1/4, 1/4)`.
noncomputable def skew : PMF (Fin 3) :=
  law ![1 / 2, 1 / 4, 1 / 4] (by intro i; fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_three]; norm_num)

theorem unif_apply (i : Fin 3) : (unif i).toReal = ![1 / 3, 1 / 3, 1 / 3] i :=
  law_apply _ _ _ i

theorem skew_apply (i : Fin 3) : (skew i).toReal = ![1 / 2, 1 / 4, 1 / 4] i :=
  law_apply _ _ _ i

/-! ### Rock, paper, scissors -/

-- Rock `0`, paper `1`, scissors `2`: paper beats rock, rock beats scissors, scissors beat paper.
noncomputable def rps : Fin 3 → Fin 3 → ℝ := ![![1 / 2, 0, 1], ![1, 1 / 2, 0], ![0, 1, 1 / 2]]

theorem rps_sym : ∀ y y', rps y y' + rps y' y = 1 := by
  intro y y'
  fin_cases y <;> fin_cases y' <;> norm_num [rps]

-- With the uniform law every answer wins half of the time.
theorem winRate_rps_unif : winRate rps unif = fun _ => 1 / 2 := by
  funext y
  simp only [winRate, Fin.sum_univ_three, unif_apply]
  fin_cases y <;> norm_num [rps]

-- With the uniform law the uniform law is a von Neumann winner, and the best reward explains
-- nothing: its error is that of a constant reward.
theorem rps_unif :
    IsVonNeumannWinner rps unif ∧
      fitError rps unif (winRate rps unif) = fitError rps unif (fun _ => 0) := by
  refine ⟨(constant_win_rate_iff_winner rps_sym unif).2.1 ⟨1 / 2, fun y => ?_⟩, ?_⟩
  · rw [winRate_rps_unif]
  · rw [winRate_rps_unif]
    simp [fitError]

-- With the law `(1/2, 1/4, 1/4)` the win rates are `(1/2, 5/8, 3/8)`.
theorem winRate_rps_skew : winRate rps skew = ![1 / 2, 5 / 8, 3 / 8] := by
  funext y
  simp only [winRate, Fin.sum_univ_three, skew_apply]
  fin_cases y <;> norm_num [rps]

theorem rps_skew :
    variance (fun y => (skew y).toReal) (winRate rps skew) = 1 / 128 ∧
      fitError rps skew (winRate rps skew) = 9 / 64 ∧ ¬ IsVonNeumannWinner rps skew := by
  have hvar : variance (fun y => (skew y).toReal) (winRate rps skew) = 1 / 128 := by
    rw [winRate_rps_skew]
    simp only [variance, expectation, Fin.sum_univ_three, skew_apply]
    norm_num
  refine ⟨hvar, ?_, fun h => ?_⟩
  · rw [(reward_fit_of_preference rps_sym skew).2.1, hvar]
    simp only [Fin.sum_univ_three, skew_apply]
    norm_num [rps]
  · have hpos : ∀ y, skew y ≠ 0 := by
      intro y
      fin_cases y <;> exact law_ne_zero _ _ _ _ (by norm_num)
    obtain ⟨c, hc⟩ := ((constant_win_rate_iff_winner rps_sym skew).2.2 hpos).mp h
    have h0 := hc 0
    have h1 := hc 1
    rw [winRate_rps_skew] at h0 h1
    norm_num at h0 h1
    linarith

/-! ### A preference that comes from a reward -/

-- The preference `1/2 + s(y) - s(y')` with `s = (0, 1/10, 1/5)`.
noncomputable def score : Fin 3 → ℝ := ![0, 1 / 10, 1 / 5]

noncomputable def transitive (y y' : Fin 3) : ℝ := 1 / 2 + score y - score y'

theorem transitive_sym : ∀ y y', transitive y y' + transitive y' y = 1 := by
  intro y y'
  simp only [transitive]
  ring

-- Nothing is left: for every law, the residual is `1/2`, and the win rates are the scores up to
-- a constant.
theorem transitive_residual (μ : PMF (Fin 3)) :
    residual transitive μ = (fun _ _ => 1 / 2) ∧
      ∃ c, ∀ y, score y = winRate transitive μ y + c := by
  have h := (preference_decomposition transitive_sym μ).2.2.2 score (fun _ _ => 1 / 2)
    (fun y y' => by simp only [transitive]; ring) (fun y => by
      rw [← sum_mul, sum_toReal_eq_one, one_mul])
  exact ⟨h.2.symm, h.1⟩

end CSLibExtTest.MachineLearning.PreferenceDecomposition
