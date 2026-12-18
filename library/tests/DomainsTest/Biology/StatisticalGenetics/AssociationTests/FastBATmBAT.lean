/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.FastBATmBAT
public import Domains.Biology.PopulationGenetics.Admixture.GaussianProjection

/-! # Tests for the fastBAT and mBAT statistics

For independent SNPs ($R = I_3$) the fastBAT statistic is the inverse-covariance quadratic form, so
chi-square with $3$ degrees of freedom, and the mBAT statistic of the identity is the fastBAT
statistic. For two SNPs in perfect LD,
$R = (1, 1)^\top (1, 1)$ is singular, and the mBAT null law still applies.
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.FastBATmBAT

open MeasureTheory ProbabilityTheory Matrix WithLp
open Domains.Biology.StatisticalGenetics.FastBATmBAT
open MathlibExt.LinearAlgebra.Matrix.QuadraticFormCongruence (quadForm)

/-- For independent SNPs the fastBAT statistic is chi-square with $3$ degrees of freedom. -/
example : (multivariateGaussian 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)).map fastBAT =
    chiSquareMeasure 3 := by
  have h := MathlibExt.Biology.PopulationGenetics.Admixture.map_quadForm_multivariateGaussian
    (ι := Fin 3) PosDef.one (by simp)
  have h1 : (fastBAT : EuclideanSpace ℝ (Fin 3) → ℝ) =
      fun w => quadForm (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ (fun i => w i) := by
    funext w
    simp [fastBAT, quadForm]
  rw [h1]
  simpa using h

/-- The mBAT statistic of the identity is the fastBAT statistic. -/
example (z : EuclideanSpace ℝ (Fin 3)) : mBAT (1 : Matrix (Fin 3) (Fin 3) ℝ) z = fastBAT z := by
  simp [mBAT, fastBAT, spectralPseudoInverse, quadForm]

/-- Two SNPs in perfect LD: the LD matrix $(1, 1)^\top (1, 1)$ is singular. -/
theorem det_perfectLD : (vecMulVec ![1, 1] ![1, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
  simp [det_fin_two]

/-- The LD matrix of two SNPs in perfect LD is positive semidefinite. -/
theorem posSemidef_perfectLD :
    (vecMulVec ![1, 1] ![1, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have hR := posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℝ)
  have hstar : star (![1, 1] : Fin 2 → ℝ) = ![1, 1] := by
    ext i
    fin_cases i <;> simp
  rwa [hstar] at hR

/-- For two SNPs in perfect LD the mBAT null law applies. -/
example : (multivariateGaussian 0 (vecMulVec ![1, 1] ![1, 1] : Matrix (Fin 2) (Fin 2) ℝ)).map
    (mBAT (vecMulVec ![1, 1] ![1, 1])) = chiSquareMeasure
      (Finset.univ.filter fun j => 0 < posSemidef_perfectLD.isHermitian.eigenvalues j).card := by
  have hne : (vecMulVec ![1, 1] ![1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [vecMulVec_apply] at this
  exact (map_mBAT_multivariateGaussian posSemidef_perfectLD hne).2

end DomainsTest.Biology.StatisticalGenetics.FastBATmBAT
