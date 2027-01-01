/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.GenomicControlDivergence

/-!
# Tests for genomic-control inflation under population divergence

Assume the allele-frequency difference of a marker is centred normal with the variance of the
divergence model. With no divergence the statistic has the law of a chi-square variable with one
degree of freedom; with divergence its law is that law times the inflation factor, and the
scores of such markers form a common-inflation model with that factor.
-/

open MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.GenomicControlDivergence
open MathlibExt.Biology.StatisticalGenetics.RareVariantInference.GenomicControl

-- Without divergence (`F = 0`) the statistic has the chi-square law with one degree of freedom.
example {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {d : Ω → ℝ}
    (hd : HasLaw d (gaussianReal 0 ((1 / 4 : ℝ) * (2 * 0 + 2 / (100 : ℕ))).toNNReal) P) :
    P.map (fun ω => (100 : ℕ) * (d ω ^ 2 / (2 * (1 / 4 : ℝ)))) = chiSquareMeasure 1 := by
  have h := map_trendStat_eq_chiSquare_scaled (P := P) (N := 100) (p := 1 / 2) (F := 0)
    (by norm_num) (by norm_num) le_rfl (by norm_num at hd ⊢; exact hd)
  rw [show ((1 : ℝ) / 2) * (1 - 1 / 2) = 1 / 4 by norm_num] at h
  rw [h]
  simp

-- With `N = 100` and `F = 0.01` the law is the chi-square law scaled by `λ = 2`.
example {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {d : Ω → ℝ}
    (hd : HasLaw d
      (gaussianReal 0 ((1 / 2 : ℝ) * (1 - 1 / 2) * (2 * 0.01 + 2 / (100 : ℕ))).toNNReal) P) :
    P.map (fun ω => (100 : ℕ) * (d ω ^ 2 / (2 * ((1 / 2 : ℝ) * (1 - 1 / 2))))) =
      (chiSquareMeasure 1).map ((2 : ℝ) * ·) := by
  have h := map_trendStat_eq_chiSquare_scaled (P := P) (N := 100) (p := 1 / 2) (F := 0.01)
    (by norm_num) (by norm_num) (by norm_num) hd
  rw [h]
  norm_num

-- Markers share the factor whatever their frequencies: two markers at any frequencies give a
-- common-inflation model with λ = 2, and each score squared and divided by λ is chi-square.
example {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Bool → ℝ}
    (hp : ∀ j, 0 < p j * (1 - p j)) {d : Bool → Ω → ℝ}
    (hd : ∀ j, HasLaw (d j)
      (gaussianReal 0 (p j * (1 - p j) * (2 * (0.01 : ℝ) + 2 / (100 : ℕ))).toNNReal) P) :
    ∃ G : CommonInflationModel P Bool, (G.lam : ℝ) = 2 ∧
      ∀ j, HasLaw (fun ω => G.score j ω ^ 2 / G.lam) (chiSquareMeasure 1) P := by
  obtain ⟨G, hlam, -, hsq⟩ :=
    exists_commonInflationModel (P := P) (N := 100) (by norm_num) (by norm_num) hp hd
  exact ⟨G, by rw [hlam]; norm_num, hsq⟩
