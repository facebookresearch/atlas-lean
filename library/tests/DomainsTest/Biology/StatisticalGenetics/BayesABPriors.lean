/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.BayesABPriors

/-!
# Tests for the BayesA and BayesB marker-effect priors

* With `π = 0` the variance prior is the scaled inverse chi-square law (BayesA).
* The variance conditional: the conjugate slab when `π = 0`, the atom at zero for zero effects
  when `π > 0`.
* The isotropic segment Gaussian is a probability measure, and normalization leaves a
  probability measure unchanged.
* With zero genotype codes the genomic response is the intercept plus the residual.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Domains.Biology.StatisticalGenetics.BayesABPriors
open scoped BigOperators NNReal

namespace DomainsTest.Biology.StatisticalGenetics.BayesABPriors

/-- With no spike weight, the variance prior is the scaled inverse chi-square law. -/
example (ν s2 : ℝ) : variancePrior ν s2 0 = scaledInverseChiSquare ν s2 := by
  simp [variancePrior]

/-- With no spike weight, the variance conditional is the conjugate slab. -/
example (d : ℕ) (ν s2 : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    varianceUpdate d ν s2 0 g =
      scaledInverseChiSquare (ν + d) ((ν * s2 + ∑ k, g k ^ 2) / (ν + d)) := by
  simp [varianceUpdate]

/-- With positive spike weight, zero effects give the atom at zero. -/
example (d : ℕ) (ν s2 π : ℝ) (hπ : 0 < π) :
    varianceUpdate d ν s2 π 0 = Measure.dirac 0 := by
  simp [varianceUpdate, hπ]

/-- The isotropic segment Gaussian is a probability measure. -/
example (d : ℕ) (v : ℝ) : IsProbabilityMeasure (segmentGaussian d v) := by
  unfold segmentGaussian
  infer_instance

/-- Normalization leaves a probability measure unchanged. -/
example (P : Measure ℝ) [IsProbabilityMeasure P] :
    Domains.Biology.StatisticalGenetics.BayesABPriors.normalize P = P := by
  simp [Domains.Biology.StatisticalGenetics.BayesABPriors.normalize]

/-- With zero genotype codes, the response is the intercept plus the residual. -/
example (m n : ℕ) (d : Fin m → ℕ) (μ : ℝ)
    (z : ((j : Fin m) → ℝ × EuclideanSpace ℝ (Fin (d j))) × (Fin n → ℝ)) (i : Fin n) :
    genomicResponse m n d μ (fun _ _ _ => 0) z i = μ + z.2 i := by
  simp [genomicResponse]

open WantedExt.Biology.BayesABPriorsWanted

-- With zero spike weight, the scalar effect with ν = 3/2 and s² = 4 has the scaled Student law.
example : (segmentPrior 1 (3 / 2) 4 0).map (fun z => z.2 (0 : Fin 1)) =
    (studentMeasure (3 / 2)).map (fun t => 2 * t) := by
  obtain ⟨_, _, _, _, _, marg, _, _, _⟩ := bayesA_bayesB_marker_priors 1 (by decide)
    (fun _ => 1) (fun _ => by decide) (3 / 2) 4 0 (by norm_num) (by norm_num) le_rfl zero_le_one
  have h₄ : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  simpa only [h₄] using (marg 0 0).1

-- With an interior spike weight, the two variance samplers behave differently at zero.
example (X : Matrix (Fin 1) (Fin 1) ℝ) (b y : EuclideanSpace ℝ (Fin 1)) :
    gibbsVarianceStep 1 1 2 1 (1 / 2) X b y 1 0 = Measure.dirac 0 ∧
    0 < collapsedMHStep 1 1 2 1 (1 / 2) X b y 1 0 {v | v ≠ 0} := by
  obtain ⟨_, _, _, _, _, _, _, _, update⟩ := bayesA_bayesB_marker_priors 1 (by decide)
    (fun _ => 1) (fun _ => by decide) 2 1 (1 / 2) (by norm_num) zero_lt_one (by norm_num)
    (by norm_num)
  obtain ⟨_, _, _, _, _, _, _, _, gibbs, _, _, _, leave, _⟩ :=
    update 0 1 (by decide) X b y 1 zero_lt_one
  exact ⟨gibbs (by norm_num), leave (by norm_num)⟩

-- At the pure spike endpoint, the event of zero effects has probability one.
example : segmentPrior 2 1 1 1 {z | z.2 = 0} = 1 := by
  obtain ⟨_, _, _, _, _, _, _, spike, _⟩ := bayesA_bayesB_marker_priors 1 (by decide)
    (fun _ => 2) (fun _ => by decide) 1 1 1 zero_lt_one zero_lt_one zero_le_one le_rfl
  simpa using (spike 0).1

end DomainsTest.Biology.StatisticalGenetics.BayesABPriors
