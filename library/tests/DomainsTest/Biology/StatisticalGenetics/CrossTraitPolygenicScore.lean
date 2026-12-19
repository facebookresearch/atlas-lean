/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.CrossTraitPolygenicScore
public import DomainsTest.Biology.StatisticalGenetics.GenomicPrediction
import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# Tests for the cross-trait polygenic score

A witness cross-trait model on the uniform four-point space `μ4` with one marker: the
effect-estimate model `P1` of the genomic-prediction tests (effect `had 1`, error `had 2`,
`h² = s² = 1/4`) and the same effect `had 1` on the second trait (`σ₁₂ = 1/4`). The target sample
is a second copy of `μ4` with genotype `2 · had 1` (second moment `1`). The moment formulas give
`Var(Ŝ) = 1/2`, `cov(Ŝ, Y₂) = 1/4` and, with no target error, `R² = 1/2`; the power of the
association test at zero `R²` is the level of the test. Two examples use the theorem beyond the
cited setting: a negative factor `A = -1`, and a target error equal to the genotype itself.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction (PRSModel)
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability (corrSq)
open Domains.Biology.StatisticalGenetics.CrossTraitPolygenicScore
open MathlibExtTest.Biology.StatisticalGenetics.LDScore (μ4 had integral_μ4)
open MathlibExtTest.Biology.StatisticalGenetics.GenomicPrediction (P1)

namespace DomainsTest.Biology.StatisticalGenetics.CrossTraitPolygenicScore

/-- A witness cross-trait model with one marker: `P1` with the same effect `had 1` on the second
trait. -/
noncomputable def crossWitness : CrossTraitPRSModel μ4 1 where
  toPRSModel := P1
  sigma12 := 1 / 4
  beta2 := fun _ => had 1
  memLp_beta2 := fun _ => MemLp.of_discrete
  integral_beta_mul_beta2 := by
    intro k
    simp [P1, integral_μ4, had]
    norm_num
  integral_err_mul_beta2 := by
    intro k
    simp [P1, integral_μ4, had]
    norm_num

/-- Target genotype of the one marker: `2 · had 1`, with second moment `1`. -/
noncomputable def targetGenotype : Fin 1 → Fin 4 → ℝ := fun _ ξ => 2 * had 1 ξ

theorem memLp_targetGenotype (k : Fin 1) : MemLp (targetGenotype k) 2 μ4 := MemLp.of_discrete

theorem integral_targetGenotype_mul (j k : Fin 1) :
    ∫ ξ, targetGenotype j ξ * targetGenotype k ξ ∂μ4 = if j = k then 1 else 0 := by
  simp [Subsingleton.elim j k, targetGenotype, integral_μ4, had]
  norm_num

theorem integral_betaHat_crossWitness (k : Fin 1) :
    ∫ ω, crossWitness.betaHat k ω ∂μ4 = 0 := by
  simp [PRSModel.betaHat, crossWitness, P1, integral_μ4, had]
  norm_num

theorem s2_crossWitness : crossWitness.s2 = 1 / (4 : ℕ) := by
  norm_num [crossWitness, P1]

/-- The three moment formulas on the witness, with no target error:
`Var(Ŝ) = 1 · (1/4 + 1/4)`, `cov(Ŝ, Y₂) = 1 · 1/4`. -/
example :
    Var[polygenicScore crossWitness.betaHat targetGenotype; μ4.prod μ4] = 1 / 2 ∧
      cov[polygenicScore crossWitness.betaHat targetGenotype,
        fun z => polygenicScore crossWitness.beta2 targetGenotype z + (0 : Fin 4 → ℝ) z.2;
        μ4.prod μ4] = 1 / 4 := by
  obtain ⟨hV, hC, -⟩ := crossWitness.corrSq_polygenicScore_of_s2 one_ne_zero four_ne_zero
    s2_crossWitness integral_betaHat_crossWitness memLp_targetGenotype
    integral_targetGenotype_mul (e := 0) MemLp.of_discrete
  rw [hV, hC]
  norm_num [crossWitness, P1]

/-- With no target error, `Var(Y₂) = 1/4`, so `R² = (1/4)² / ((1/4 + 1/4) · 1/4) = 1/2`. -/
example :
    corrSq (μ4.prod μ4) (polygenicScore crossWitness.betaHat targetGenotype)
      (fun z => polygenicScore crossWitness.beta2 targetGenotype z + (0 : Fin 4 → ℝ) z.2) =
      1 / 2 := by
  obtain ⟨-, -, hR, -⟩ := crossWitness.corrSq_polygenicScore_of_s2 one_ne_zero four_ne_zero
    s2_crossWitness integral_betaHat_crossWitness memLp_targetGenotype
    integral_targetGenotype_mul (e := 0) MemLp.of_discrete
  have hY : (fun z => polygenicScore crossWitness.beta2 targetGenotype z + (0 : Fin 4 → ℝ) z.2) =
      polygenicScore crossWitness.beta2 targetGenotype := by
    funext z
    simp
  have hVY : Var[polygenicScore crossWitness.beta2 targetGenotype; μ4.prod μ4] = 1 / 4 := by
    rw [variance_polygenicScore (fun _ => MemLp.of_discrete)
      (fun _ => by simp [crossWitness, integral_μ4, had]; norm_num) memLp_targetGenotype
      integral_targetGenotype_mul]
    simp [crossWitness, integral_μ4, had]
    norm_num
  rw [hR, hY, hVY]
  norm_num [crossWitness, P1]

/-- The mean squared error of the shrunk estimate at the minimizing factor
`A = σ₁² / (σ₁² + 1 / n₁) = 1/2` is `σ₁² (1 / n₁) / (σ₁² + 1 / n₁) = 1/8`, and doubling the
estimate adds `σ₁² + 3 / n₁ = 1`. -/
example (k : Fin 1) :
    ∫ ω, ((1 / 4 : ℝ) / 1 / ((1 / 4 : ℝ) / 1 + 1 / 4) * crossWitness.betaHat k ω -
        crossWitness.beta k ω) ^ 2 ∂μ4 = 1 / 8 ∧
      ∫ ω, (2 * crossWitness.betaHat k ω - crossWitness.beta k ω) ^ 2 ∂μ4 -
        ∫ ω, (crossWitness.betaHat k ω - crossWitness.beta k ω) ^ 2 ∂μ4 = 1 := by
  obtain ⟨-, -, -, -, -, hM⟩ := crossWitness.corrSq_polygenicScore_of_s2 one_ne_zero
    four_ne_zero s2_crossWitness integral_betaHat_crossWitness memLp_targetGenotype
    integral_targetGenotype_mul (e := 0) MemLp.of_discrete
  obtain ⟨-, -, -, hmin, h2⟩ := hM k
  have hh : crossWitness.h2 = 1 / 4 := rfl
  simp only [hh, Nat.cast_one, Nat.cast_ofNat] at hmin h2
  refine ⟨?_, ?_⟩
  · rw [hmin]
    norm_num
  · rw [h2]
    norm_num

/-- A negative common factor, `A = -1`, leaves `R²` unchanged. -/
example :
    corrSq (μ4.prod μ4)
        (polygenicScore (fun k ω => -1 * crossWitness.betaHat k ω) targetGenotype)
        (fun z => polygenicScore crossWitness.beta2 targetGenotype z + (0 : Fin 4 → ℝ) z.2) =
      corrSq (μ4.prod μ4) (polygenicScore crossWitness.betaHat targetGenotype)
        (fun z => polygenicScore crossWitness.beta2 targetGenotype z + (0 : Fin 4 → ℝ) z.2) := by
  obtain ⟨-, -, -, -, h3, -⟩ := crossWitness.corrSq_polygenicScore_of_s2 one_ne_zero
    four_ne_zero s2_crossWitness integral_betaHat_crossWitness memLp_targetGenotype
    integral_targetGenotype_mul (e := 0) MemLp.of_discrete
  exact (h3 (-1) (by norm_num)).1

/-- A target error equal to the genotype itself, so correlated with it, still gives
`cov(Ŝ, Y₂) = 1 · 1/4`. -/
example :
    cov[polygenicScore crossWitness.betaHat targetGenotype,
      fun z => polygenicScore crossWitness.beta2 targetGenotype z + targetGenotype 0 z.2;
      μ4.prod μ4] = 1 / 4 := by
  obtain ⟨-, hC, -⟩ := crossWitness.corrSq_polygenicScore_of_s2 one_ne_zero four_ne_zero
    s2_crossWitness integral_betaHat_crossWitness memLp_targetGenotype
    integral_targetGenotype_mul (memLp_targetGenotype 0)
  rw [hC]
  norm_num [crossWitness]

/-- At `R² = 0` the power of the association test is its level `α`, for `0 < α < 1`. -/
example (n₂ : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : associationPower n₂ α 0 = α := by
  have hc := continuous_cdf_gaussianReal 0 (one_ne_zero : (1 : NNReal) ≠ 0)
  have hu1 : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu2 : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  simp only [associationPower, mul_zero, zero_div, Real.sqrt_zero, sub_zero]
  rw [cdf_cdfQuantile_eq_of_continuous _ hc hu1, cdf_cdfQuantile_eq_of_continuous _ hc hu2]
  ring

/-- Boundary: with `x / 0 = 0`, `R² = 1` gives the noncentrality `n₂ / 0 = 0` and so the same
value as `R² = 0`. -/
example (n₂ : ℕ) (α : ℝ) : associationPower n₂ α 1 = associationPower n₂ α 0 := by
  simp [associationPower]

end DomainsTest.Biology.StatisticalGenetics.CrossTraitPolygenicScore
