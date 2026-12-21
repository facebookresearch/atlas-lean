/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.LDCorrelatedStatistics

/-! # Tests for the multivariate normal laws of LD-correlated association statistics

* A genotype matrix of six individuals at two SNPs, standardized, whose columns have correlation
  $1/3$, satisfies the hypotheses of `hasLaw_associationStatistics`.
* With $\sigma = 1$, $e$ the identity on $N(0, I_6)$ and the first SNP causal with effect $b$, the
  statistic of the causal SNP has law $N(\sqrt 6\, b, 1)$, the two statistics have covariance
  $1/3$, and the pair is bivariate normal with means $\sqrt 6\, b$ and $\sqrt 6\, b / 3$.
* With both SNPs causal, of opposite signs, and the common noncentrality $\lambda$, the statistics
  have law $N((2 \lambda / 3, -2 \lambda / 3), \Sigma)$.
* With noncentralities $\Lambda \sim N(0, I_2)$ independent of $e$, the two factors of the product
  of $N(0, I_2)$ and $N(0, I_6)$, the statistics have law $N(0, \Sigma + \Sigma^2)$, with
  $\Sigma + \Sigma^2 = \begin{pmatrix} 19/9 & 1 \\ 1 & 19/9 \end{pmatrix}$.
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.LDCorrelatedStatistics

open MeasureTheory ProbabilityTheory Matrix WithLp
open Domains.Biology.StatisticalGenetics.LDCorrelatedStatistics
open MathlibExt.Biology.StatisticalGenetics.LDScore
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction
open scoped RealInnerProductSpace

-- Two SNPs typed in six individuals: the columns of `geno`.
private def geno : Matrix (Fin 6) (Fin 2) ℝ := !![1, 1; 1, 1; 1, -1; -1, 1; -1, -1; -1, -1]

private theorem geno_standardized : IsStandardized geno := by
  intro k
  fin_cases k <;> simp [geno, Fin.sum_univ_succ] <;> norm_num

-- Their LD matrix: correlation `1 / 3`.
private noncomputable def ld : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 3; 1 / 3, 1]

private theorem ld_eq : ∀ i j, ld i j = ldCorr geno i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ld, geno, ldCorr, Fin.sum_univ_succ] <;> norm_num

-- The association statistics for `σ = 1`.
private noncomputable def stat (y : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 fun j => √((6 : ℕ) : ℝ) * marginalEstimate geno (ofLp y) j / 1

example (μ b : ℝ) :
    HasLaw (fun z => stat (μ • toLp 2 (fun _ => 1) + b • toLp 2 (fun k => geno k 0) + z) 0)
        (gaussianReal (√6 * b) 1) (multivariateGaussian 0 ((1 : ℝ) ^ 2 • 1)) ∧
      cov[fun z => stat (μ • toLp 2 (fun _ => 1) + b • toLp 2 (fun k => geno k 0) + z) 0,
        fun z => stat (μ • toLp 2 (fun _ => 1) + b • toLp 2 (fun k => geno k 0) + z) 1;
        multivariateGaussian 0 ((1 : ℝ) ^ 2 • 1)] = 1 / 3 ∧
      HasLaw (fun z => !₂[stat (μ • toLp 2 (fun _ => 1) + b • toLp 2 (fun k => geno k 0) + z) 0,
          stat (μ • toLp 2 (fun _ => 1) + b • toLp 2 (fun k => geno k 0) + z) 1])
        (multivariateGaussian !₂[√6 * b, √6 * b / 3] !![1, 1 / 3; 1 / 3, 1])
        (multivariateGaussian 0 ((1 : ℝ) ^ 2 • 1)) := by
  have main := hasLaw_associationStatistics (P := multivariateGaussian 0 ((1 : ℝ) ^ 2 • 1))
    (by norm_num) geno_standardized ld ld_eq one_pos stat (fun _ _ => rfl) (e := id) HasLaw.id
  obtain ⟨h1, h2, h3, -⟩ := main.1 0 μ b (√6 * b) _ (by simp) (fun _ => rfl)
  refine ⟨h1, by simpa [ld] using h2 0 1, ?_⟩
  have hm : (!₂[ld 0 0 * (√6 * b), ld 1 0 * (√6 * b)] : EuclideanSpace ℝ (Fin 2)) =
      !₂[√6 * b, √6 * b / 3] := by
    congr 1
    ext k
    fin_cases k
    · simp [ld]
    · simp [ld]
      ring
  have hc : (!![1, ld 0 1; ld 0 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1 / 3; 1 / 3, 1] := by
    simp [ld]
  have h := h3 0 1
  rw [hm, hc] at h
  exact h

example (μ l : ℝ) :
    HasLaw (fun z => stat (μ • toLp 2 (fun _ => 1) +
        toLp 2 (geno *ᵥ fun i => l * 1 / √((6 : ℕ) : ℝ) *
          (![SignType.pos, SignType.neg] i : ℝ)) + z))
      (multivariateGaussian !₂[2 * l / 3, -(2 * l / 3)] ld)
      (multivariateGaussian 0 ((1 : ℝ) ^ 2 • 1)) := by
  have main := hasLaw_associationStatistics (P := multivariateGaussian 0 ((1 : ℝ) ^ 2 • 1))
    (by norm_num) geno_standardized ld ld_eq one_pos stat (fun _ _ => rfl) (e := id) HasLaw.id
  have h := main.2.1 ![SignType.pos, SignType.neg] μ l _ (fun _ => rfl)
  have hm : l • toEuclideanLin ld (toLp 2 fun i => ((![SignType.pos, SignType.neg] i : SignType) :
      ℝ)) = !₂[2 * l / 3, -(2 * l / 3)] := by
    ext k
    fin_cases k <;> simp [ld, toLpLin_apply, dotProduct, Fin.sum_univ_succ] <;> ring
  rw [hm] at h
  exact h

example (μ : ℝ) :
    HasLaw (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 6) =>
        stat (μ • toLp 2 (fun _ => 1) +
          toLp 2 (geno *ᵥ fun i => 1 / √((6 : ℕ) : ℝ) * p.1 i) + p.2))
      (multivariateGaussian 0 !![19 / 9, 1; 1, 19 / 9])
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 6)) ((1 : ℝ) ^ 2 • 1))) := by
  have main := hasLaw_associationStatistics
    (P := (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 6)) ((1 : ℝ) ^ 2 • 1)))
    (by norm_num) geno_standardized ld ld_eq one_pos stat (fun _ _ => rfl) (e := Prod.snd)
    ⟨by fun_prop, measurePreserving_snd.map_eq⟩
  have h := (main.2.2 Prod.fst 1 μ _ PosSemidef.one ⟨by fun_prop, measurePreserving_fst.map_eq⟩
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id) (fun _ => rfl)).2
  have hm : ld + ld * 1 * ld = !![19 / 9, 1; 1, 19 / 9] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ld] <;> norm_num
  rw [hm] at h
  exact h

end DomainsTest.Biology.StatisticalGenetics.LDCorrelatedStatistics
