/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.GenomicSEM

/-! # Genomic SEM: triangular coordinates, weighting and the single-indicator boundary -/

open MeasureTheory Matrix ProbabilityTheory WantedExt.Biology.GenomicSEMWanted

example : vech !![(1 : ℝ), 2; 3, 4] ⟨(1, 0), by decide⟩ = 3 := rfl

example {k : ℕ} (D : LDSCInput k) : discrepancy D D.S = 0 := by
  simp [discrepancy]

example : (chiSquareNull (1 - 1) : Measure ℝ) = Measure.dirac 0 := by
  simp [chiSquareNull]

example : (chiSquareNull 1 : Measure ℝ) = chiSquareMeasure 1 := by
  simp [chiSquareNull]

-- With a single unit loading the common pathway already saturates the observations.
-- Its statistic cannot strictly exceed zero, at any sample size.
example {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (J : SNPFit 1 m Ω P (fun _ => 1)) (j : Fin m) (n : ℕ) (ω : Ω) :
    ¬ flagsHeterogeneity J j n ω 0 := by
  have h := isMinOn_iff.mp (J.commonFit j n ω) (J.marginalEffect j n ω 0) (Set.mem_univ _)
  have he : J.marginalEffect j n ω = J.marginalEffect j n ω 0 • (fun _ => (1 : ℝ)) := by
    funext i
    fin_cases i
    simp
  have hz : J.marginalEffect j n ω - J.marginalEffect j n ω 0 • (fun _ => (1 : ℝ)) = 0 :=
    sub_eq_zero.mpr he
  simp only [hz, mulVec_zero, dotProduct_zero] at h
  rw [flagsHeterogeneity, qSNP, J.commonStatistic, J.independentStatistic, add_sub_cancel_left]
  exact not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h)
