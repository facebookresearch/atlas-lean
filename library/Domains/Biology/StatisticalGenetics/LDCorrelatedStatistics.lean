/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import MathlibExt.Probability.Distributions.GaussianConditioning
public import MathlibExt.Probability.Distributions.GaussianDifference

/-! # Multivariate normal laws of LD-correlated association statistics

In a fine-mapping study, $n$ individuals are typed at the $m$ SNPs of a region, with a genotype
matrix $X$ whose columns $x_1, \dots, x_m \in \mathbb R^n$ are standardized,
$\mathbf 1^\top x_i = 0$ and $x_i^\top x_i = n$, and a quantitative phenotype $y \in \mathbb R^n$
follows the linear model $y = \mu \mathbf 1 + X \beta + e$ with residual
$e \sim N(0, \sigma^2 I_n)$. The marginal association statistic of SNP $i$ is
$S_i = \sqrt n\, \hat\beta_i / \sigma$, with $\hat\beta_i = x_i^\top y / n$ its least-squares
effect estimate, and the linkage disequilibrium (LD) between the SNPs is their correlation matrix
$\Sigma$, $\Sigma_{ij} = x_i^\top x_j / n$. As an affine image of $e$, the vector $S$ is
multivariate normal, with mean $\Sigma \lambda$ for the noncentralities
$\lambda_i = \sqrt n\, \beta_i / \sigma$ and covariance $\Sigma$; it stays multivariate normal
when the noncentralities are drawn from a centred normal law independent of $e$.

## Main results

- `hasLaw_associationStatistics`: in this setting, with $n \ge 1$ and $\sigma > 0$, for one causal
  SNP $c$, $S_c \sim N(\lambda_c, 1)$, $\operatorname{Cov}(S_i, S_j) = \Sigma_{ij}$, and
  $(S_i, S_j)$ is bivariate normal with means $\Sigma_{ic} \lambda_c$, $\Sigma_{jc} \lambda_c$, unit
  variances and covariance $\Sigma_{ij}$; for a causal configuration $c \in \{-1, 0, 1\}^m$ with a
  common noncentrality $\lambda$, $S \sim N(\lambda \Sigma c, \Sigma)$; and for noncentralities
  $\Lambda \sim N(0, \Sigma_c)$ independent of $e$, with $\Sigma_c$ positive semidefinite,
  $\Sigma \Lambda \sim N(0, \Sigma \Sigma_c \Sigma)$ and
  $S \sim N(0, \Sigma + \Sigma \Sigma_c \Sigma)$.

## Notes

The laws are exact for every $n \ge 1$, since $S$ divides by the residual standard deviation
$\sigma$ itself; the source states the marginal laws of $\sqrt n\, \hat\beta_c / \sigma$ and
$\sqrt n\, \hat\beta_i / \sigma$, and their covariance, this way. Its association statistic
divides by an estimate of $\sigma$, which gives a noncentral $t$ statistic, approximated by
$N(\lambda_c, 1)$ for large $n$, and its joint laws are stated for that statistic; that statistic
is not treated here. The source takes $\Sigma_c$ diagonal, with the prior variance of the
noncentrality of a causal SNP on the causal SNPs and a small constant $\epsilon > 0$ on the others;
the theorem holds for every positive semidefinite $\Sigma_c$.

The genotype matrix is standardized in the sense of `IsStandardized`, the LD matrix is `ldCorr`,
and the estimate $\hat\beta_i$ is the marginal least-squares estimate `marginalEstimate`,
$x_i^\top y / (x_i^\top x_i)$, which is $x_i^\top y / n$ for a standardized genotype matrix.

## References

- F. Hormozdiari, E. Kostem, E. Y. Kang, B. Pasaniuc and E. Eskin, "Identifying causal variants
  at loci with multiple signals of association", Genetics 198(2) (2014), 497–508,
  https://doi.org/10.1534/genetics.114.167908, read in its copy on PubMed Central (PMC4196608):
  Materials and Methods, "Data-generating model for fine-mapping studies", "A new framework for
  computing the posterior probability of causal SNP statuses from GWAS data" (Equation 1) and
  "Generalized framework for a locus with multiple causal SNPs with different NCP values"
  (Equation 3 and the display after it).
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.LDCorrelatedStatistics

open MeasureTheory ProbabilityTheory Matrix WithLp MetaMathlibExt
open MathlibExt.Biology.StatisticalGenetics.LDScore
open MathlibExt.Biology.StatisticalGenetics.GenomicPrediction
open scoped RealInnerProductSpace

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

-- The matrix `A` with `A y = (⟪x i, y⟫ / (σ √n))ᵢ`.
private noncomputable def scoreMatrix (x : κ → EuclideanSpace ℝ ι) (σ : ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun i k => x i k / (σ * √(Fintype.card ι))

omit [Fintype κ] [DecidableEq κ] in
private theorem toEuclideanLin_scoreMatrix_apply (x : κ → EuclideanSpace ℝ ι) (σ : ℝ)
    (y : EuclideanSpace ℝ ι) (i : κ) :
    toEuclideanLin (scoreMatrix x σ) y i = ⟪x i, y⟫ / (σ * √(Fintype.card ι)) := by
  simp [toLpLin_apply, scoreMatrix, mulVec, dotProduct, PiLp.inner_apply, Finset.sum_div,
    mul_comm, mul_div_assoc]

omit [Fintype κ] [DecidableEq κ] in
private theorem scoreMatrix_mul_mul_transpose [Nonempty ι] (x : κ → EuclideanSpace ℝ ι) {σ : ℝ}
    (hσ : σ ≠ 0) (i j : κ) :
    (scoreMatrix x σ * (σ ^ 2 • (1 : Matrix ι ι ℝ)) * (scoreMatrix x σ)ᵀ) i j =
      ⟪x i, x j⟫ / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs : √(Fintype.card ι : ℝ) ^ 2 = Fintype.card ι := Real.sq_sqrt hn.le
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply]
  simp only [scoreMatrix, Matrix.of_apply, Matrix.transpose_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, smul_eq_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp
  rw [hs]
  ring

omit [DecidableEq κ] in
private theorem toEuclideanLin_scoreMatrix_mean (x : κ → EuclideanSpace ℝ ι)
    (hx₁ : ∀ i, ∑ k, x i k = 0) (σ μ : ℝ) (β : κ → ℝ) :
    toEuclideanLin (scoreMatrix x σ) (μ • toLp 2 (fun _ => (1 : ℝ)) + ∑ j, β j • x j) =
      toLp 2 fun i => ∑ j, β j * ⟪x i, x j⟫ / (σ * √(Fintype.card ι)) := by
  ext i
  have h1 : ⟪x i, toLp 2 (fun _ => (1 : ℝ))⟫ = 0 := by
    simp [PiLp.inner_apply, hx₁ i]
  rw [toEuclideanLin_scoreMatrix_apply, inner_add_right, inner_smul_right, h1, inner_sum]
  simp only [inner_smul_right, mul_zero, zero_add, Finset.sum_div]

-- The law of `(⟪x i, μ 𝟙 + ∑ⱼ βⱼ xⱼ + e⟫ / (σ √n))ᵢ` for `e ~ N(0, σ² I)` and standardized `x`.
private theorem hasLaw_score [Nonempty ι] (x : κ → EuclideanSpace ℝ ι)
    (hx₁ : ∀ i, ∑ k, x i k = 0) {σ : ℝ} (hσ : σ ≠ 0) {e : Ω → EuclideanSpace ℝ ι}
    (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P) (μ : ℝ)
    (β : κ → ℝ) :
    HasLaw (fun ω => toEuclideanLin (scoreMatrix x σ)
        (μ • toLp 2 (fun _ => (1 : ℝ)) + ∑ j, β j • x j + e ω))
      (multivariateGaussian (toLp 2 fun i => ∑ j, β j * ⟪x i, x j⟫ / (σ * √(Fintype.card ι)))
        (Matrix.of fun i j => ⟪x i, x j⟫ / Fintype.card ι)) P := by
  set A := scoreMatrix x σ
  set c : EuclideanSpace ℝ κ := toEuclideanLin A (μ • toLp 2 (fun _ => (1 : ℝ)) + ∑ j, β j • x j)
  have hc : c = toLp 2 fun i => ∑ j, β j * ⟪x i, x j⟫ / (σ * √(Fintype.card ι)) :=
    toEuclideanLin_scoreMatrix_mean x hx₁ σ μ β
  have hPSD : (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hlaw : HasLaw (fun z => c + toEuclideanLin A z)
      (multivariateGaussian c (Matrix.of fun i j => ⟪x i, x j⟫ / Fintype.card ι))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) := by
    refine ⟨by fun_prop, ?_⟩
    have hmeasA : Measurable (toEuclideanLin A) := (continuous_toEuclideanLin A).measurable
    rw [show (fun z => c + toEuclideanLin A z) = (c + ·) ∘ toEuclideanLin A from rfl,
      ← Measure.map_map (measurable_const_add c) hmeasA,
      map_toEuclideanLin_multivariateGaussian A 0 hPSD, map_add_multivariateGaussian]
    congr 1
    · simp
    · ext i j
      exact scoreMatrix_mul_mul_transpose x hσ i j
  rw [← hc]
  convert hlaw.comp he using 2 with ω
  simp [c, map_add]

-- The theorem for genotype vectors `x i` indexed by finite types.
private theorem hasLaw_associationStatistics_aux [IsProbabilityMeasure P] [Nonempty ι]
    (x : κ → EuclideanSpace ℝ ι) (hx₁ : ∀ i, ∑ k, x i k = 0)
    (hx₂ : ∀ i, ‖x i‖ ^ 2 = Fintype.card ι)
    (R : Matrix κ κ ℝ) (hR : ∀ i j, R i j = ⟪x i, x j⟫ / Fintype.card ι)
    {σ : ℝ} (hσ : 0 < σ) (S : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (hS : ∀ y i, S y i = √(Fintype.card ι) * (⟪x i, y⟫ / ‖x i‖ ^ 2) / σ)
    {e : Ω → EuclideanSpace ℝ ι} (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P) :
    (∀ (c : κ) (μ b l : ℝ) (y : Ω → EuclideanSpace ℝ ι), l = √(Fintype.card ι) * b / σ →
        (∀ ω, y ω = μ • toLp 2 (fun _ => 1) + b • x c + e ω) →
        HasLaw (fun ω => S (y ω) c) (gaussianReal l 1) P ∧
        (∀ i j, cov[fun ω => S (y ω) i, fun ω => S (y ω) j; P] = R i j) ∧
        (∀ i j, HasLaw (fun ω => !₂[S (y ω) i, S (y ω) j])
          (multivariateGaussian !₂[R i c * l, R j c * l] !![1, R i j; R i j, 1]) P) ∧
        ∀ j, R j c * l = R c j * (R c c * l)) ∧
    (∀ (c : κ → SignType) (μ l : ℝ) (y : Ω → EuclideanSpace ℝ ι),
        (∀ ω, y ω = μ • toLp 2 (fun _ => 1) +
          ∑ i, (l * σ / √(Fintype.card ι) * c i) • x i + e ω) →
        HasLaw (fun ω => S (y ω))
          (multivariateGaussian (l • toEuclideanLin R (toLp 2 fun i => (c i : ℝ))) R) P) ∧
    ∀ (Λ : Ω → EuclideanSpace ℝ κ) (Rc : Matrix κ κ ℝ) (μ : ℝ) (y : Ω → EuclideanSpace ℝ ι),
      Rc.PosSemidef → HasLaw Λ (multivariateGaussian 0 Rc) P → Λ ⟂ᵢ[P] e →
      (∀ ω, y ω = μ • toLp 2 (fun _ => 1) +
        ∑ i, (σ / √(Fintype.card ι) * Λ ω i) • x i + e ω) →
      HasLaw (fun ω => toEuclideanLin R (Λ ω)) (multivariateGaussian 0 (R * Rc * R)) P ∧
      HasLaw (fun ω => S (y ω)) (multivariateGaussian 0 (R + R * Rc * R)) P := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsq : √(Fintype.card ι : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have hs2 : √(Fintype.card ι : ℝ) ^ 2 = Fintype.card ι := Real.sq_sqrt hn.le
  have hσ' : σ ≠ 0 := hσ.ne'
  set A := scoreMatrix x σ
  -- the statistics are the linear map `A`
  have hSA : ∀ y, S y = toEuclideanLin A y := by
    intro y
    ext i
    rw [hS, toEuclideanLin_scoreMatrix_apply, hx₂]
    field_simp
    rw [hs2, mul_comm]
  have hRA : R = A * (σ ^ 2 • (1 : Matrix ι ι ℝ)) * Aᵀ := by
    ext i j
    rw [hR, scoreMatrix_mul_mul_transpose x hσ' i j]
  have hPSD : (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hRpsd : R.PosSemidef := by
    rw [hRA]
    simpa [conjTranspose_eq_transpose_of_trivial] using hPSD.mul_mul_conjTranspose_same A
  have hRdiag : ∀ i, R i i = 1 := fun i => by
    rw [hR, real_inner_self_eq_norm_sq, hx₂, div_self hn.ne']
  have hRsymm : ∀ i j, R i j = R j i := fun i j => by rw [hR, hR, real_inner_comm]
  have hRT : Rᵀ = R := by ext i j; exact hRsymm j i
  have hR' : (Matrix.of fun i j => ⟪x i, x j⟫ / Fintype.card ι) = R := by
    ext i j; rw [hR]; rfl
  -- the general law
  have hgen : ∀ (μ : ℝ) (β : κ → ℝ), HasLaw (fun ω => S (μ • toLp 2 (fun _ => 1) +
      ∑ j, β j • x j + e ω))
      (multivariateGaussian (toLp 2 fun i => ∑ j, R i j * (√(Fintype.card ι) * β j / σ)) R) P := by
    intro μ β
    have h := hasLaw_score (P := P) x hx₁ hσ' he μ β
    rw [hR'] at h
    convert h using 2 with ω
    · exact hSA _
    · congr 1
      funext i
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hR]
      field_simp
      rw [hs2]
  refine ⟨?_, ?_, ?_⟩
  · intro c μ b l y hl hy
    have hm : (toLp 2 fun i => ∑ j, R i j * (√(Fintype.card ι) * (Pi.single c b : κ → ℝ) j / σ)) =
        toLp 2 fun i => R i c * l := by
      congr 1
      funext i
      simp only [Pi.single_apply, mul_ite, mul_zero, ite_div, zero_div, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, hl]
    have hlaw : HasLaw (fun ω => S (y ω))
        (multivariateGaussian (toLp 2 fun i => R i c * l) R) P := by
      have h := hgen μ (Pi.single c b)
      rw [hm] at h
      convert h using 3 with ω
      rw [hy]
      simp [Pi.single_apply]
    refine ⟨?_, ?_, ?_, fun j => by rw [hRdiag, one_mul, hRsymm]⟩
    · have h := (measurePreserving_eval_multivariateGaussian hRpsd (i := c)).comp_hasLaw hlaw
      simp only [hRdiag, one_mul, Real.toNNReal_one] at h
      exact h
    · intro i j
      rw [hlaw.covariance_fun_comp (f := fun z => z i) (g := fun z => z j) (by fun_prop)
        (by fun_prop)]
      exact covariance_eval_multivariateGaussian hRpsd i j
    · intro i j
      set M : Matrix (Fin 2) κ ℝ := Matrix.of ![Pi.single i 1, Pi.single j 1] with hMdef
      have hM : ∀ z : EuclideanSpace ℝ κ, toEuclideanLin M z = !₂[z i, z j] := by
        intro z
        ext k
        fin_cases k <;> simp [M, toLpLin_apply, dotProduct, Pi.single_apply]
      have hlawM : HasLaw (toEuclideanLin M)
          (multivariateGaussian (toEuclideanLin M (toLp 2 fun i => R i c * l)) (M * R * Mᵀ))
          (multivariateGaussian (toLp 2 fun i => R i c * l) R) :=
        ⟨(continuous_toEuclideanLin M).measurable.aemeasurable,
          map_toEuclideanLin_multivariateGaussian M _ hRpsd⟩
      have hMRM : M * R * Mᵀ = !![1, R i j; R i j, 1] := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [M, Matrix.mul_apply, Pi.single_apply, hRdiag, hRsymm j i]
      have h := hlawM.comp hlaw
      rw [hM, hMRM] at h
      convert h using 1
      funext ω
      simp [hM]
  · intro c μ l y hy
    have hmean : (toLp 2 fun i => ∑ j, R i j *
        (√(Fintype.card ι) * (l * σ / √(Fintype.card ι) * (c j : ℝ)) / σ)) =
        l • toEuclideanLin R (toLp 2 fun i => (c i : ℝ)) := by
      ext i
      simp only [toLpLin_apply, PiLp.smul_apply, mulVec, dotProduct, Finset.mul_sum, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    have h := hgen μ (fun i => l * σ / √(Fintype.card ι) * c i)
    rw [hmean] at h
    convert h using 3 with ω
    rw [hy]
  · intro Λ Rc μ y hRc hΛ hind hy
    have hRmeas : Measurable (toEuclideanLin R) := (continuous_toEuclideanLin R).measurable
    have hAmeas : Measurable (toEuclideanLin (-A)) := (continuous_toEuclideanLin (-A)).measurable
    have hRRc : (R * Rc * R).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial, hRT] using hRc.mul_mul_conjTranspose_same R
    have h1 : HasLaw (fun ω => toEuclideanLin R (Λ ω)) (multivariateGaussian 0 (R * Rc * R)) P := by
      have hm : HasLaw (toEuclideanLin R) (multivariateGaussian 0 (R * Rc * R))
          (multivariateGaussian 0 Rc) := by
        refine ⟨hRmeas.aemeasurable, ?_⟩
        rw [map_toEuclideanLin_multivariateGaussian R 0 hRc, map_zero, hRT]
      exact hm.comp hΛ
    -- `-A e` has the law `N(0, Σ)` of `A e`
    have h2 : HasLaw (fun ω => toEuclideanLin (-A) (e ω)) (multivariateGaussian 0 R) P := by
      have hm : HasLaw (toEuclideanLin (-A)) (multivariateGaussian 0 R)
          (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) := by
        refine ⟨hAmeas.aemeasurable, ?_⟩
        rw [map_toEuclideanLin_multivariateGaussian (-A) 0 hPSD, map_zero, hRA]
        simp [Matrix.transpose_neg]
      exact hm.comp he
    refine ⟨h1, ?_⟩
    have hsplit : (fun ω => S (y ω)) =
        fun ω => toEuclideanLin R (Λ ω) - toEuclideanLin (-A) (e ω) := by
      funext ω
      rw [hy, hSA, map_add, toEuclideanLin_scoreMatrix_mean x hx₁ σ μ, map_neg, LinearMap.neg_apply,
        sub_neg_eq_add]
      congr 1
      ext i
      simp only [toLpLin_apply, PiLp.toLp_apply, mulVec, dotProduct, hR]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
      rw [hs2]
      ring
    have h := (hind.comp hRmeas hAmeas).hasLaw_sub_multivariateGaussian hRRc hRpsd h1 h2
    rw [sub_zero, add_comm] at h
    rw [hsplit]
    exact h

/-- **LD-correlated association statistics are multivariate normal.** Let $n \ge 1$ individuals
be typed at $m$ SNPs, with an $n \times m$ genotype matrix $X$ whose columns
$x_1, \dots, x_m \in \mathbb R^n$ are standardized: $\mathbf 1^\top x_i = 0$ and
$x_i^\top x_i = n$. Let $\Sigma$ be the $m \times m$ matrix of their correlations (linkage
disequilibrium), $\Sigma_{ij} = x_i^\top x_j / n$. Let $\sigma > 0$, let $e$ be a random vector in
$\mathbb R^n$ with law $N(0, \sigma^2 I_n)$ under a probability measure, and for a phenotype
$y \in \mathbb R^n$ let $S_i = \sqrt n\, \hat\beta_i / \sigma$ be the marginal association
statistic of SNP $i$, with $\hat\beta_i = x_i^\top y / (x_i^\top x_i) = x_i^\top y / n$. Let
$\mu \in \mathbb R$.

1. **One causal SNP.** Let $c$ be a SNP, $\beta_c \in \mathbb R$,
   $y = \mu \mathbf 1 + \beta_c x_c + e$ and $\lambda_c = \sqrt n\, \beta_c / \sigma$. Then
   $S_c \sim N(\lambda_c, 1)$, and for all SNPs $i$ and $j$,
   $\operatorname{Cov}(S_i, S_j) = \Sigma_{ij}$ and $(S_i, S_j)^\top$ has the bivariate normal law
   with means $\Sigma_{ic} \lambda_c$ and $\Sigma_{jc} \lambda_c$, variances $1$ and covariance
   $\Sigma_{ij}$, a degenerate law when $i = j$. The noncentrality $\Sigma_{jc} \lambda_c$ of SNP
   $j$ is $\Sigma_{cj}$ times the noncentrality $\Sigma_{cc} \lambda_c$ of the causal SNP.
2. **Causal configurations.** Let $c \in \{-1, 0, 1\}^m$ record, for each SNP, a positive effect,
   no effect or a negative effect, let $\lambda \in \mathbb R$, and let
   $y = \mu \mathbf 1 + X \beta + e$ with $\beta_i = \lambda \sigma c_i / \sqrt n$, that is,
   $\sqrt n\, \beta_i / \sigma = \lambda c_i$ (the common noncentrality $\lambda$ of the causal
   SNPs, signed by $c$). Then $S \sim N(\lambda \Sigma c, \Sigma)$.
3. **Random effect sizes.** Let $\Sigma_c$ be a positive semidefinite $m \times m$ matrix, let
   $\Lambda$ be a random vector in $\mathbb R^m$ with law $N(0, \Sigma_c)$, independent of $e$, and
   let $y = \mu \mathbf 1 + X \beta + e$ with $\beta_i = \sigma \Lambda_i / \sqrt n$ ($\Lambda$
   is the vector of noncentralities). Then the induced noncentrality $\Sigma \Lambda$ has law
   $N(0, \Sigma \Sigma_c \Sigma)$, and $S \sim N(0, \Sigma + \Sigma \Sigma_c \Sigma)$.

Source: F. Hormozdiari, E. Kostem, E. Y. Kang, B. Pasaniuc and E. Eskin, Genetics 198(2) (2014),
497–508, read in its copy on PubMed Central (PMC4196608), Materials and Methods: "Data-generating
model for fine-mapping studies" (item 1), Equation (1) (item 2) and the display after Equation (3)
(item 3). The source's version: with $\sigma$ itself, it states that
$\sqrt n\, \hat\beta_c / \sigma \sim N(\lambda_c, 1)$ and
$\sqrt n\, \hat\beta_i / \sigma \sim N(r \lambda_c, 1)$, for the correlation $r$ of SNP $i$ with the
causal SNP $c$, and that their covariance is $r$. It states the pair law, Equation (1) and the
display after Equation (3) for its association statistic, which divides by an estimate of
$\sigma$, a noncentral $t$ statistic that it approximates by $N(\lambda_c, 1)$ for large $n$, and
its $\Sigma_c$ is diagonal, with the prior variance of the noncentrality of a causal SNP on the
causal SNPs and a small constant $\epsilon > 0$ on the others. The covariance of every pair of
statistics, the joint laws (the pair law and items 2 and 3) with $\sigma$ itself for every
$n \ge 1$, and item 3 for every positive semidefinite $\Sigma_c$ are derived here. -/
theorem hasLaw_associationStatistics [IsProbabilityMeasure P] {N M : ℕ} (hN : 0 < N)
    {X : Matrix (Fin N) (Fin M) ℝ} (hX : IsStandardized X)
    (R : Matrix (Fin M) (Fin M) ℝ) (hR : ∀ i j, R i j = ldCorr X i j)
    {σ : ℝ} (hσ : 0 < σ) (S : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (hS : ∀ y j, S y j = √(N : ℝ) * marginalEstimate X (ofLp y) j / σ)
    {e : Ω → EuclideanSpace ℝ (Fin N)} (he : HasLaw e (multivariateGaussian 0 (σ ^ 2 • 1)) P) :
    (∀ (c : Fin M) (μ b l : ℝ) (y : Ω → EuclideanSpace ℝ (Fin N)), l = √(N : ℝ) * b / σ →
        (∀ ω, y ω = μ • toLp 2 (fun _ => 1) + b • toLp 2 (fun k => X k c) + e ω) →
        HasLaw (fun ω => S (y ω) c) (gaussianReal l 1) P ∧
        (∀ i j, cov[fun ω => S (y ω) i, fun ω => S (y ω) j; P] = R i j) ∧
        (∀ i j, HasLaw (fun ω => !₂[S (y ω) i, S (y ω) j])
          (multivariateGaussian !₂[R i c * l, R j c * l] !![1, R i j; R i j, 1]) P) ∧
        ∀ j, R j c * l = R c j * (R c c * l)) ∧
    (∀ (c : Fin M → SignType) (μ l : ℝ) (y : Ω → EuclideanSpace ℝ (Fin N)),
        (∀ ω, y ω = μ • toLp 2 (fun _ => 1) +
          toLp 2 (X *ᵥ fun i => l * σ / √(N : ℝ) * c i) + e ω) →
        HasLaw (fun ω => S (y ω))
          (multivariateGaussian (l • toEuclideanLin R (toLp 2 fun i => (c i : ℝ))) R) P) ∧
    ∀ (Λ : Ω → EuclideanSpace ℝ (Fin M)) (Rc : Matrix (Fin M) (Fin M) ℝ) (μ : ℝ)
      (y : Ω → EuclideanSpace ℝ (Fin N)),
      Rc.PosSemidef → HasLaw Λ (multivariateGaussian 0 Rc) P → Λ ⟂ᵢ[P] e →
      (∀ ω, y ω = μ • toLp 2 (fun _ => 1) +
        toLp 2 (X *ᵥ fun i => σ / √(N : ℝ) * Λ ω i) + e ω) →
      HasLaw (fun ω => toEuclideanLin R (Λ ω)) (multivariateGaussian 0 (R * Rc * R)) P ∧
      HasLaw (fun ω => S (y ω)) (multivariateGaussian 0 (R + R * Rc * R)) P := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  -- the genotype vectors are the columns of `X`
  set x : Fin M → EuclideanSpace ℝ (Fin N) := fun i => toLp 2 fun k => X k i with hxdef
  have hx₁ : ∀ i, ∑ k, x i k = 0 := fun i => (hX i).1
  have hx₂ : ∀ i, ‖x i‖ ^ 2 = Fintype.card (Fin N) := fun i => by
    rw [EuclideanSpace.norm_sq_eq, Fintype.card_fin]
    simpa [x, Real.norm_eq_abs, sq_abs] using (hX i).2
  have hR' : ∀ i j, R i j = ⟪x i, x j⟫ / Fintype.card (Fin N) := fun i j => by
    rw [hR, ldCorr, Fintype.card_fin]
    simp [x, PiLp.inner_apply, mul_comm]
  have hS' : ∀ y i, S y i = √(Fintype.card (Fin N) : ℝ) * (⟪x i, y⟫ / ‖x i‖ ^ 2) / σ := by
    intro y i
    have hd : (Xᵀ * X) i i = N := by
      simpa [Matrix.mul_apply, pow_two] using (hX i).2
    have hv : (Xᵀ *ᵥ ofLp y) i = ⟪x i, y⟫ := by
      simp [x, PiLp.inner_apply, mulVec, dotProduct, mul_comm]
    rw [hS, hx₂ i, marginalEstimate, hd, hv, Fintype.card_fin]
  have hXv : ∀ β : Fin M → ℝ, toLp 2 (X *ᵥ β) = ∑ i, β i • x i := fun β => by
    ext k
    simp [x, mulVec, dotProduct, mul_comm]
  have h := hasLaw_associationStatistics_aux (P := P) x hx₁ hx₂ R hR' hσ S hS' he
  simp only [Fintype.card_fin] at h
  refine ⟨fun c μ b l y hl hy => h.1 c μ b l y hl hy, fun c μ l y hy => h.2.1 c μ l y ?_,
    fun Λ Rc μ y hRc hΛ hind hy => h.2.2 Λ Rc μ y hRc hΛ hind ?_⟩
  · intro ω
    rw [hy, hXv]
  · intro ω
    rw [hy, hXv]

end Domains.Biology.StatisticalGenetics.LDCorrelatedStatistics
