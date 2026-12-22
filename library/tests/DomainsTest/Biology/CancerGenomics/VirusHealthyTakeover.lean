/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.VirusHealthyTakeover

/-!
# Tests for healthy-population extinction

The examples use positive initial populations and a positive lysis rate. The offspring and burst
laws isolate the two sufficient conditions and the case where survival has positive probability.
-/

open MeasureTheory
open WantedExt.Biology.VirusHealthyTakeoverWanted
open WantedExt.Biology.VirusLyticAggressivenessWanted
open scoped ENNReal NNReal

private lemma mean_pure (n : ℕ) : (∑' k : ℕ, (k : ℝ≥0∞) * (PMF.pure n) k) = n := by
  rw [tsum_eq_single n]
  · simp
  · intro k hk
    simp [PMF.pure_apply, hk]

private lemma mean_pure_lt_top (n : ℕ) :
    (∑' k : ℕ, (k : ℝ≥0∞) * (PMF.pure n) k) < ⊤ := by
  rw [mean_pure]
  exact ENNReal.natCast_lt_top n

example (P : (ℕ × ℕ) → PMF (ℕ × ℕ)) (hP : IsVirusKernel (PMF.pure 0) (PMF.pure 0) 1 P) :
    healthyExtinctionProbability 1 P (2, 3) = 1 := by
  apply (healthyExtinctionProbability_iff _ _ (mean_pure_lt_top 0) (mean_pure_lt_top 0)
    (by simp [PMF.pure_apply]) 2 3 (by decide) (by decide) 1 (Or.inr one_pos) P hP).mpr
  exact Or.inl (by norm_num [malthusianAlpha, mean_pure])

example (P : (ℕ × ℕ) → PMF (ℕ × ℕ)) (hP : IsVirusKernel (PMF.pure 2) (PMF.pure 1) 1 P) :
    healthyExtinctionProbability 1 P (2, 3) = 1 := by
  apply (healthyExtinctionProbability_iff _ _ (mean_pure_lt_top 2) (mean_pure_lt_top 1)
    (by simp [PMF.pure_apply]) 2 3 (by decide) (by decide) 1 (Or.inr one_pos) P hP).mpr
  exact Or.inr (by simp [PMF.pure_apply])

example (P : (ℕ × ℕ) → PMF (ℕ × ℕ)) (hP : IsVirusKernel (PMF.pure 2) (PMF.pure 0) 1 P) :
    healthyExtinctionProbability 1 P (2, 3) < 1 := by
  apply lt_of_le_of_ne measureReal_le_one
  intro h
  have h' := (healthyExtinctionProbability_iff _ _ (mean_pure_lt_top 2) (mean_pure_lt_top 0)
    (by simp [PMF.pure_apply]) 2 3 (by decide) (by decide) 1 (Or.inr one_pos) P hP).mp h
  norm_num [malthusianAlpha, mean_pure, PMF.pure_apply] at h'
