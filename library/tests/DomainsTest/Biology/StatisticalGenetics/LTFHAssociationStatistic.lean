/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.LTFHAssociationStatistic
import Mathlib.Tactic.NormNum

/-!
# Tests for the LT-FH association statistic

A continuous phenotype and a six-subject case-control sample exercise the regression
identity, both signs of an affine slope, both offspring statuses, and the empty and
zero-variance conventions. An affine asymptotic corollary exercises the calibration claim.
-/

@[expose] public section

universe u v

namespace DomainsTest.Biology.StatisticalGenetics.LTFHAssociationStatistic

open MeasureTheory ProbabilityTheory Filter Finset
open WantedExt.Biology.StatisticalGenetics.LTFHAssociationStatisticWanted
open WantedExt.Biology.StatisticalGenetics.PosteriorGeneticLiabilityWanted
open MathlibExt.Probability.Statistics.SampleCorrelation
open MathlibExt.Biology.StatisticalGenetics.CochranArmitage
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability (prevalence thresholdDensity)

private def subjects (m : ℕ) : Fin 3 × Bool :=
  match m with
  | 1 => (1, true)
  | 2 => (2, false)
  | 3 => (0, false)
  | 4 => (1, false)
  | 5 => (2, true)
  | _ => (0, false)

private noncomputable def genotype (m : ℕ) : ℝ := score (subjects m).1

private noncomputable def phenotype (m : ℕ) : ℝ := (m : ℝ) / 4 + if m = 2 then 1 / 2 else 0

example : ltFhStat genotype phenotype 6 = 324 / 113 := by
  norm_num [ltFhStat, sampleCorrSq, sampleMean, genotype, phenotype, subjects, score,
    sum_range_succ]

example : ltFhStat genotype phenotype 6 = regressionScoreStat genotype phenotype 6 := by
  apply (ltFhStat_score_test_reduction.{0, 0} genotype phenotype 6).2.2.1
  · norm_num
  · norm_num [sampleMean, genotype, subjects, score, sum_range_succ]
  · norm_num [sampleMean, phenotype, sum_range_succ]

example : sampleCorrSq genotype (fun m => 7 + 3 * phenotype m) 6 =
    sampleCorrSq genotype phenotype 6 :=
  (ltFhStat_score_test_reduction.{0, 0} genotype phenotype 6).2.2.2.1 7 3 (by norm_num)

example : sampleCorrSq genotype (fun m => 7 - 2 * phenotype m) 6 =
    sampleCorrSq genotype phenotype 6 := by
  simpa only [sub_eq_add_neg, neg_mul] using
    (ltFhStat_score_test_reduction.{0, 0} genotype phenotype 6).2.2.2.1 7 (-2) (by norm_num)

example : ltFhStat genotype (fun _ => 4) 6 = 0 := by
  norm_num [ltFhStat, sampleCorrSq, sampleMean, sum_range_succ]

example : ltFhStat (fun _ => 4) phenotype 6 = 0 := by
  norm_num [ltFhStat, sampleCorrSq, sampleMean, sum_range_succ]

example : ltFhStat genotype phenotype 0 = 0 := by
  simp [ltFhStat]

example : ltFhPValue genotype phenotype 6 =
    chiSquareMeasure 1 (Set.Ioi (324 / 113)) := by
  rw [(ltFhStat_score_test_reduction.{0, 0} genotype phenotype 6).2.1]
  congr 2
  norm_num [ltFhStat, sampleCorrSq, sampleMean, genotype, phenotype, subjects, score,
    sum_range_succ]

example : 0 < (1 / 2) * thresholdDensity 0 *
    (1 / prevalence 0 + 1 / (1 - prevalence 0)) :=
  ((ltFhStat_score_test_reduction.{0, 0} genotype phenotype 6).2.2.2.2.1
    3 (1 / 2) 0 (by norm_num) (by norm_num) subjects).1

example (n : ℕ) : posteriorTable n (1 / 2) 0 (statusOnlyConfiguration n false) =
    -((1 / 2) * thresholdDensity 0) / (1 - prevalence 0) := by
  have h := ((ltFhStat_score_test_reduction.{0, 0} genotype phenotype 6).2.2.2.2.1
    n (1 / 2) 0 (by norm_num) (by norm_num) subjects).2.1 0
  simpa [subjects, caseInd] using h

example (n : ℕ) : posteriorTable n (1 / 2) 0 (statusOnlyConfiguration n true) =
    -((1 / 2) * thresholdDensity 0) / (1 - prevalence 0) +
      (1 / 2) * thresholdDensity 0 * (1 / prevalence 0 + 1 / (1 - prevalence 0)) := by
  have h := ((ltFhStat_score_test_reduction.{0, 0} genotype phenotype 6).2.2.2.2.1
    n (1 / 2) 0 (by norm_num) (by norm_num) subjects).2.1 1
  simpa [subjects, caseInd] using h

example (n : ℕ) : ltFhStat genotype
    (fun m => posteriorTable n (1 / 2) 0 (statusOnlyConfiguration n (subjects m).2)) 6 =
      9 / 8 := by
  change ltFhStat (fun m => score (subjects m).1) _ 6 = _
  rw [((ltFhStat_score_test_reduction.{0, 0} genotype phenotype 6).2.2.2.2.1
    n (1 / 2) 0 (by norm_num) (by norm_num) subjects).2.2.1]
  norm_num [sampleCorrSq, sampleMean, subjects, score, caseInd, sum_range_succ]

example (n : ℕ) : ltFhStat genotype
    (fun m => posteriorTable n (1 / 2) 0 (statusOnlyConfiguration n (subjects m).2)) 6 =
      caStat (fun m (_ : Unit) => subjects m) 6 () :=
  ((ltFhStat_score_test_reduction.{0, 0} genotype phenotype 6).2.2.2.2.1
    n (1 / 2) 0 (by norm_num) (by norm_num) subjects).2.2.2

example {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ × ℝ) (hi : iIndepFun X P)
    (hid : ∀ m, IdentDistrib (X m) (X 0) P P)
    (hnull : IndepFun (fun ω => (X 0 ω).1) (fun ω => (X 0 ω).2) P)
    (hx : MemLp (fun ω => (X 0 ω).1) 2 P) (hy : MemLp (fun ω => (X 0 ω).2) 2 P)
    (hvx : 0 < Var[fun ω => (X 0 ω).1; P]) (hvy : 0 < Var[fun ω => (X 0 ω).2; P])
    {Ω' : Type v} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : Ω' → ℝ) (hZ : HasLaw Z (chiSquareMeasure 1) P') :
    TendstoInDistribution
      (fun M ω => ltFhStat (fun m => (X m ω).1) (fun m => 7 - 2 * (X m ω).2) M)
      atTop Z (fun _ => P) P' := by
  have h := (ltFhStat_score_test_reduction.{u, v} genotype phenotype 6).2.2.2.2.2
    P X hi hid hnull hx hy hvx hvy P' Z hZ
  convert h using 1
  funext M ω
  unfold ltFhStat
  congr 1
  simpa only [sub_eq_add_neg, neg_mul] using
    (ltFhStat_score_test_reduction.{0, 0} (fun m => (X m ω).1) (fun m => (X m ω).2) M).2.2.2.1
      7 (-2) (by norm_num)

end DomainsTest.Biology.StatisticalGenetics.LTFHAssociationStatistic
