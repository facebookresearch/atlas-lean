/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.EggerRegressionDilution

/-!
# MR-Egger regression dilution tests

The corollary `DomainsTest.Biology.StatisticalGenetics.EggerRegressionDilution.nonzero_effect_cases`
specializes the regression-dilution theorem to a causal effect of two, a dilution factor of
nine tenths, the positive design `(1, 2, 3, 4)`, and a first-order weight bound of one hundred.
The examples also check a concrete three-strength witness and a negative untruncated statistic.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
  (eggerSlope eggerIntercept ivwWeight weightedMean weightedCov)
open MathlibExt.Probability.Statistics.MetaAnalysis (cochranQ inverseVarianceWeights)
open WantedExt.Biology.StatisticalGenetics.EggerRegressionDilutionWanted

namespace DomainsTest.Biology.StatisticalGenetics.EggerRegressionDilution

private theorem nonzero_effect_cases {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (γ α εX εY : ℕ → Ω → ℝ)
    (σX σY : ℝ≥0) (hσX : 0 < σX) (hσY : 0 < σY)
    (hmeas : ∀ j, Measurable (fun ω => ((γ j ω, α j ω), (εX j ω, εY j ω))))
    (hiid : ∀ j, IdentDistrib (fun ω => ((γ j ω, α j ω), (εX j ω, εY j ω)))
      (fun ω => ((γ 0 ω, α 0 ω), (εX 0 ω, εY 0 ω))) μ μ)
    (hvariants : iIndepFun (fun j ω => ((γ j ω, α j ω), (εX j ω, εY j ω))) μ)
    (horiented : ∀ᵐ ω ∂μ, 0 < γ 0 ω)
    (hγ : MemLp (γ 0) 2 μ) (hα : MemLp (α 0) 2 μ)
    (hspread : 0 < Var[γ 0; μ])
    (hinside : IndepFun (γ 0) (α 0) μ)
    (herrors : IndepFun (fun ω => (γ 0 ω, α 0 ω)) (fun ω => (εX 0 ω, εY 0 ω)) μ)
    (hnonoverlap : IndepFun (εX 0) (εY 0) μ)
    (hXlaw : HasLaw (εX 0) (gaussianReal 0 (σX ^ 2)) μ)
    (hYlaw : HasLaw (εY 0) (gaussianReal 0 (σY ^ 2)) μ)
    (hD : Var[γ 0; μ] / (Var[γ 0; μ] + (σX : ℝ) ^ 2) = 9 / 10) :
    let D := Var[γ 0; μ] / (Var[γ 0; μ] + (σX : ℝ) ^ 2)
    let x : Fin 4 → ℝ := ![1, 2, 3, 4]
    let b := fun ω => eggerSlope (fun _ => 1) x (fun j => εY j ω)
    let a := fun ω => eggerIntercept (fun _ => 1) x (fun j => εY j ω)
    Var[fun ω => γ 0 ω + εX 0 ω; μ] = Var[γ 0; μ] + (σX : ℝ) ^ 2 ∧
    D = Var[γ 0; μ] / Var[fun ω => γ 0 ω + εX 0 ω; μ] ∧
    0 < 2 * D ∧ 2 * D < 2 ∧ |2 * D| ≤ 2 ∧
    TendstoInMeasure μ (slopeSample γ α εX εY 2) atTop (fun _ => 9 / 5) ∧
    cov[b, a; μ] = -(5 / 2) * Var[b; μ] ∧ cov[b, a; μ] < 0 ∧
    |2 * D - 2| = 1 / 5 ∧
    (∃ g : Fin 3 → ℝ,
      (∀ j, 0 < g j ∧ 100 < ivwWeight g (fun _ => 1) j) ∧
      (∀ i j, |g i - g j| ≤ 2) ∧ cochranQ (fun _ => 1) g = 2 ∧ i2GX g (fun _ => 1) = 0) := by
  dsimp only
  obtain ⟨hvar, hratio, hpos, hlt, hbound, hlimit, hfixed, hatten, hwitness⟩ :=
    tendsto_eggerSlope_i2GX μ γ α εX εY 2 σX σY hσX hσY hmeas hiid hvariants
      horiented hγ hα hspread hinside herrors hnonoverlap hXlaw hYlaw
  let x : Fin 4 → ℝ := ![1, 2, 3, 4]
  have hx : ∀ j, 0 < x j := by intro j; fin_cases j <;> norm_num [x]
  have hmean : weightedMean (fun _ => 1) x = 5 / 2 := by
    norm_num [weightedMean, x, Fin.sum_univ_succ]
  have hcov : weightedCov (fun _ => 1) x x = 5 / 4 := by
    norm_num [weightedCov, weightedMean, x, Fin.sum_univ_succ]
  obtain ⟨hcoveq, hcovneg⟩ := hfixed 0 x hx (by rw [hcov]; norm_num)
  refine ⟨hvar, hratio, mul_pos (by norm_num) hpos, ?_, ?_, ?_, ?_, hcovneg, ?_, hwitness 100⟩
  · linarith
  · simpa only [abs_of_pos (by norm_num : 0 < (2 : ℝ))] using hbound
  · convert hlimit using 1
    funext ω
    rw [hD]
    norm_num
  · simpa only [hmean] using hcoveq
  · have ha := hatten hD
    norm_num at ha
    exact ha

example :
    (∀ j : Fin 3, 0 < (![11, 12, 13] : Fin 3 → ℝ) j ∧
      100 < ivwWeight ![11, 12, 13] (fun _ => 1) j) ∧
    (∀ i j : Fin 3, |(![11, 12, 13] : Fin 3 → ℝ) i - ![11, 12, 13] j| ≤ 2) ∧
    cochranQ (fun _ => 1) ![11, 12, 13] = 2 ∧
    i2GX ![11, 12, 13] (fun _ => 1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [ivwWeight]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · norm_num [cochranQ, inverseVarianceWeights, Fin.sum_univ_succ]
  · norm_num [i2GX, cochranQ, inverseVarianceWeights, Fin.sum_univ_succ]

example : i2GX ![1, 1, 2] (fun _ => 1) = -2 := by
  norm_num [i2GX, cochranQ, inverseVarianceWeights, Fin.sum_univ_succ]

end DomainsTest.Biology.StatisticalGenetics.EggerRegressionDilution
