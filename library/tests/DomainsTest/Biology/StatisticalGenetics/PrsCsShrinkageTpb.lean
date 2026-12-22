/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PrsCsShrinkageTpb

/-!
# Tests for PRS-CS shrinkage

The single-marker example uses independent Gaussian effects and noise on their product space.
-/

open MeasureTheory ProbabilityTheory Matrix
open WantedExt.Biology.StatisticalGenetics.PrsCsShrinkageTpbWanted
open MathlibExt.Biology.StatisticalGenetics.PolygenicRiskScore

example : shrinkageFactor 2 3 = 1 / 7 := by norm_num [shrinkageFactor]

-- A non-unit global scale changes the density even for unit shape parameters.
example : tpbDensityReal 1 1 2 (1 / 2) = 8 / 9 := by
  norm_num [tpbDensityReal, Real.Gamma_one, Real.Gamma_nat_eq_factorial]

example (a b φ : ℝ) : tpbDensityReal a b φ 0 = 0 ∧ tpbDensityReal a b φ 1 = 0 := by
  simp [tpbDensityReal]

private abbrev E := EuclideanSpace ℝ (Fin 1)
private abbrev Mat := Matrix (Fin 1) (Fin 1) ℝ

-- With prior variance 2 and noise variance 1, the posterior mean is two thirds of the score.
-- The same instantiation checks that the two beta shapes are reversed, not preserved.
example :
    let μ := (multivariateGaussian (0 : E) (2 • (1 : Mat))).prod
      (multivariateGaussian (0 : E) (1 : Mat))
    condExp (.comap (fun ω : E × E => (ω.1 + ω.2) 0) inferInstance) μ (fun ω => ω.1 0) =ᵐ[μ]
      (fun ω => (2 / 3 : ℝ) * (ω.1 + ω.2) 0) ∧
    Measure.map (shrinkageFactor 1) ((gammaMeasure 3 1).bind (fun δ => gammaMeasure 2 δ)) =
      betaMeasure 3 2 := by
  intro μ
  have hT : priorScale 1 (fun _ : Fin 1 => 2) = 2 • (1 : Mat) := by
    ext i j
    fin_cases i; fin_cases j; norm_num [priorScale]
  have h := posteriorMean_shrinkage_tpb 1 1 one_pos one_pos μ (1 : Mat) Prod.fst Prod.snd
    measurable_fst measurable_snd (indepFun_prod measurable_id measurable_id) 1 1
    (fun _ => 2) one_pos one_pos (fun _ => by norm_num) (by simp [μ, hT]) (by simp [μ])
    2 3 (by norm_num) (by norm_num)
  have hD : ldMatrix (1 : Mat) = 1 := by
    ext i j
    fin_cases i; fin_cases j; norm_num [MathlibExt.Biology.StatisticalGenetics.LDScore.ldCorr]
  refine ⟨?_, h.2.2.2.1.trans h.2.2.2.2⟩
  convert h.2.2.1 hD 0 using 1 <;> norm_num [marginalEstimates, toEuclideanLin, shrinkageFactor]

-- Two identical standardized columns give singular LD. Both marginal scores are 3;
-- the regularized posterior assigns 1 to each marker rather than inverting LD itself.
example :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, -1]
    let y := WithLp.toLp 2 (![3, -3] : Fin 2 → ℝ)
    toEuclideanLin (ldMatrix Z + (priorScale 1 (fun _ => 1))⁻¹)⁻¹ (marginalEstimates Z y) =
      WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ) := by
  intro Z y
  have hT : priorScale 1 (fun _ : Fin 2 => 1) = 1 := by simp [priorScale]
  have hA : ldMatrix Z + 1 = !![2, 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Z, Matrix.add_apply, MathlibExt.Biology.StatisticalGenetics.LDScore.ldCorr,
        Fin.sum_univ_two]
  rw [hT, inv_one, hA, Matrix.inv_def, det_fin_two_of, adjugate_fin_two_of]
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> norm_num [Z, y, marginalEstimates, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Ring.inverse_eq_inv]
