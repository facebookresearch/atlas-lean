/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.BOLTLMM
public import Domains.Biology.StatisticalGenetics.Eigenstrat
public import Domains.Biology.StatisticalGenetics.GREMLREML

/-!
# Selecting a genetic relationship matrix with principal components as fixed effects

* `IsPCSelectFit`: PC-Select, a fit of the linear mixed model whose fixed effects are the top `k`
  principal components of the genotype matrix and whose relationship matrix is the genetic
  relationship matrix of selected background SNPs, with the variance components estimated by
  restricted maximum likelihood.
* `reml_starProjection_orthogonal`: when the contrast matrix annihilates the components (as an error
  contrast of their design does), restricted maximum likelihood depends on the selected genotypes
  and on the phenotypes only through their projections onto the orthogonal complement of the span of
  the components; the relationship matrix of the projected genotypes vanishes on that span.
-/

public section

namespace Domains.Biology.StatisticalGenetics.PCSelect

open Matrix WithLp
open MathlibExt.Biology.StatisticalGenetics
open MathlibExt.Biology.StatisticalGenetics.Eigenstrat (adjusted
  adjusted_eq_starProjection_orthogonal axes normalizedGenotype topAxesSpan)
open MathlibExt.Biology.StatisticalGenetics.GREMLREML (gremlCov remlProj)
open MathlibExt.Probability.Statistics.LinearModel (IsErrorContrast remlLogLik)

variable {N M s : ℕ} {r : Type*} [Fintype r] [DecidableEq r]

-- The design matrix of the top `k` axes of variation, indexed by the axes `i` with `i < k`, and
-- the relationship matrix of the selected columns of the normalized genotypes, are written out
-- in the statements below.

/-- **Selecting a genetic relationship matrix with principal components as fixed effects
(PC-Select).** Let $C$ be the genotype matrix of $N$ individuals at $M$ markers, $k$ a number of
principal components, $j_1, \dots, j_s$ selected background SNPs, $y \in \mathbb{R}^N$ the
phenotypes and $B$ a real matrix with $N$ columns. Let $X$ be the matrix whose columns are the top
$k$ axes of variation of $C$, its top $k$ principal components (all $N$ axes when $k \ge N$), and
let $K = Z Z^\top / s$ be the genetic relationship matrix of the selected SNPs ($K = 0$ when
$s = 0$), where $Z$ is the $N \times s$ matrix of the columns $j_1, \dots, j_s$ of the normalized
genotype matrix of $C$, whose column $j$ is column $j$ of $C$ centered and divided by
$\sqrt{\hat p_j (1 - \hat p_j)}$, with $\hat p_j$ half its mean, or $0$ when
$\hat p_j \notin (0, 1)$ (for example when $\hat p_j \in \{0, 1\}$). A linear mixed model
$y = X\beta + g + e$ with $g \sim \mathcal{N}(0, \sigma_g^2 K')$ and
$e \sim \mathcal{N}(0, \sigma_e^2 I)$, with a positive semidefinite relationship matrix $K'$,
genetic variance $\sigma_g^2 \ge 0$ and environmental variance $\sigma_e^2 > 0$, is a PC-Select fit
to $y$ when $K' = K$, $B$ is an error contrast of the design $X$ ($B X = 0$, $B B^\top$ is
invertible, and the numbers of rows of $B$ and of columns of $X$ add up to $N$), and
$(\sigma_g^2, \sigma_e^2)$ maximizes, over all $\theta = (\theta_1, \theta_2)$ with $\theta_1 \ge 0$
and $\theta_2 > 0$, the restricted log-likelihood of $\theta$: the logarithm of the
$\mathcal{N}(0, B (\theta_1 K + \theta_2 I) B^\top)$ density formula at $B y$.

Taking $k$, the selected SNPs and the error contrast as given, building the relationship matrix
from the normalized genotypes, and maximizing over $\theta_1 \ge 0$ and $\theta_2 > 0$, are
introduced here.

Source: as defined on the repository page [Selecting a genetic relationship matrix with
principal components as fixed
effects](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Biology/statistical-genetics/mixed-models-and-correction-for-confounding/principal-component-correction-for-stratificatio/selected-snp-relationship-matrices-with-pc-fixed-effects/selecting-a-genetic-relationship-matrix-with-principal-components-as-fixed-effects.md),
which credits [G. Tucker, A. L. Price, B. Berger, *Improving the power of GWAS and
avoiding confounding from population stratification with PC-Select* (Tables 1–2 and
Figure 1)][tucker2014improving] (not read; unverified). -/
def IsPCSelectFit (C : Matrix (Fin N) (Fin M) ℝ) (k : ℕ) (sel : Fin s → Fin M)
    (B : Matrix r (Fin N) ℝ) (y : Fin N → ℝ) (L : BOLTLMM.Model N) : Prop :=
  L.K = Matrix.of (GREML.grm ((normalizedGenotype C).submatrix id sel)) ∧
    IsErrorContrast (Matrix.of fun a (i : {i : Fin N // i.val < k}) => axes C i.1 a) B ∧
    IsMaxOn (fun θ => remlLogLik B (gremlCov L.K θ) y) {θ | 0 ≤ θ.1 ∧ 0 < θ.2} (L.σg2, L.σe2)

theorem isPCSelectFit_iff (C : Matrix (Fin N) (Fin M) ℝ) (k : ℕ) (sel : Fin s → Fin M)
    (B : Matrix r (Fin N) ℝ) (y : Fin N → ℝ) (L : BOLTLMM.Model N) :
    IsPCSelectFit C k sel B y L ↔
      L.K = Matrix.of (GREML.grm ((normalizedGenotype C).submatrix id sel)) ∧
        IsErrorContrast (Matrix.of fun a (i : {i : Fin N // i.val < k}) => axes C i.1 a) B ∧
        IsMaxOn (fun θ => remlLogLik B (gremlCov L.K θ) y) {θ | 0 ≤ θ.1 ∧ 0 < θ.2}
          (L.σg2, L.σe2) := Iff.rfl

omit [Fintype r] [DecidableEq r] in
-- A matrix annihilating the design of the top `k` axes annihilates their span.
private theorem mulVec_eq_zero_of_mem {C : Matrix (Fin N) (Fin M) ℝ} {k : ℕ}
    {B : Matrix r (Fin N) ℝ}
    (hB : B * Matrix.of (fun a (i : {i : Fin N // i.val < k}) => axes C i.1 a) = 0)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ topAxesSpan C k) : B *ᵥ ofLp v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    funext a
    have h := congrFun (congrFun hB a) ⟨i, hi⟩
    simpa [Matrix.mul_apply, mulVec, dotProduct] using h
  | zero => simp
  | add x y _ _ hx hy => simp [mulVec_add, hx, hy]
  | smul c x _ hx => simp [mulVec_smul, hx]

omit [Fintype r] [DecidableEq r] in
-- Such a matrix does not see the residual of a vector on the span.
private theorem mulVec_starProjection_orthogonal {C : Matrix (Fin N) (Fin M) ℝ} {k : ℕ}
    {B : Matrix r (Fin N) ℝ}
    (hB : B * Matrix.of (fun a (i : {i : Fin N // i.val < k}) => axes C i.1 a) = 0)
    (w : EuclideanSpace ℝ (Fin N)) :
    B *ᵥ ofLp ((topAxesSpan C k)ᗮ.starProjection w) = B *ᵥ ofLp w := by
  rw [← adjusted_eq_starProjection_orthogonal, adjusted, ofLp_sub, mulVec_sub,
    mulVec_eq_zero_of_mem hB ((topAxesSpan C k).starProjection_apply_mem w), sub_zero]

private theorem grm_eq_smul (Z : Matrix (Fin N) (Fin s) ℝ) :
    Matrix.of (GREML.grm Z) = (s : ℝ)⁻¹ • (Z * Zᵀ) := by
  ext i j
  simp [GREML.grm, Matrix.mul_apply, div_eq_inv_mul]

omit [Fintype r] [DecidableEq r] in
private theorem mul_gremlCov_mul_transpose (B : Matrix r (Fin N) ℝ)
    (Z : Matrix (Fin N) (Fin s) ℝ) (θ : ℝ × ℝ) :
    B * gremlCov (Matrix.of (GREML.grm Z)) θ * Bᵀ =
      (θ.1 * (s : ℝ)⁻¹) • ((B * Z) * (B * Z)ᵀ) + θ.2 • (B * Bᵀ) := by
  rw [gremlCov, grm_eq_smul, smul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, transpose_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **Restricted maximum likelihood projects the selected genotypes onto the orthogonal complement
of the principal components.** Let $V$ be the span of the top $k$ axes of variation of the genotype
matrix $C$ of $N$ individuals, $\Pi$ the orthogonal projection onto its orthogonal complement
$V^\perp$, $X$ the matrix whose columns are these axes, $Z$ the matrix of the selected columns
$j_1, \dots, j_s$ of the normalized genotype matrix of $C$ (column $j$ of $C$ centered and divided
by $\sqrt{\hat p_j (1 - \hat p_j)}$, with $\hat p_j$ half its mean, or $0$ when
$\hat p_j \notin (0, 1)$), $K = Z Z^\top / s$ their genetic relationship matrix and
$K_\perp = (\Pi Z)(\Pi Z)^\top / s$ the genetic relationship matrix of their projections onto
$V^\perp$ (both $0$ when $s = 0$). Let $B$ be a real matrix with $N$ columns and $B X = 0$. Then for
every $\theta = (\theta_1, \theta_2)$ and every $y \in \mathbb{R}^N$:

1. the restricted log-likelihoods agree: the logarithm of the
   $\mathcal{N}(0, B (\theta_1 K + \theta_2 I) B^\top)$ density formula at $B y$ equals that of the
   $\mathcal{N}(0, B (\theta_1 K_\perp + \theta_2 I) B^\top)$ density formula at $B \Pi y$;
2. the REML projections $B^\top (B W B^\top)^{-1} B$ agree for $W = \theta_1 K + \theta_2 I$ and
   for $W = \theta_1 K_\perp + \theta_2 I$, the inverse of a singular matrix being $0$;
3. $K_\perp v = 0$ for every $v \in V$.

Source: derived here from the repository page [Selecting a genetic relationship matrix with
principal components as fixed
effects](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Biology/statistical-genetics/mixed-models-and-correction-for-confounding/principal-component-correction-for-stratificatio/selected-snp-relationship-matrices-with-pc-fixed-effects/selecting-a-genetic-relationship-matrix-with-principal-components-as-fixed-effects.md). -/
theorem reml_starProjection_orthogonal (C : Matrix (Fin N) (Fin M) ℝ) (k : ℕ)
    (sel : Fin s → Fin M) {B : Matrix r (Fin N) ℝ}
    (hB : B * Matrix.of (fun a (i : {i : Fin N // i.val < k}) => axes C i.1 a) = 0)
    (θ : ℝ × ℝ) (y : Fin N → ℝ) :
    let Z := (normalizedGenotype C).submatrix id sel
    let Zp : Matrix (Fin N) (Fin s) ℝ := Matrix.of fun a j =>
      (topAxesSpan C k)ᗮ.starProjection (toLp 2 fun b => Z b j) a
    remlLogLik B (gremlCov (Matrix.of (GREML.grm Z)) θ) y =
        remlLogLik B (gremlCov (Matrix.of (GREML.grm Zp)) θ)
          (ofLp ((topAxesSpan C k)ᗮ.starProjection (toLp 2 y))) ∧
      remlProj B (gremlCov (Matrix.of (GREML.grm Z)) θ) =
        remlProj B (gremlCov (Matrix.of (GREML.grm Zp)) θ) ∧
      ∀ v ∈ topAxesSpan C k, Matrix.of (GREML.grm Zp) *ᵥ ofLp v = 0 := by
  intro Z Zp
  have hZ : B * Zp = B * Z := by
    ext a j
    have h := congrFun (mulVec_starProjection_orthogonal hB (toLp 2 fun b => Z b j)) a
    simpa [Zp, Matrix.mul_apply, mulVec, dotProduct] using h
  have hcov : B * gremlCov (Matrix.of (GREML.grm Z)) θ * Bᵀ =
      B * gremlCov (Matrix.of (GREML.grm Zp)) θ * Bᵀ := by
    rw [mul_gremlCov_mul_transpose, mul_gremlCov_mul_transpose, hZ]
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · rw [remlLogLik, remlLogLik, hcov, mulVec_starProjection_orthogonal hB, ofLp_toLp]
  · rw [remlProj, remlProj, hcov]
  · have hT : Zpᵀ *ᵥ ofLp v = 0 := by
      funext j
      have h := Submodule.inner_right_of_mem_orthogonal hv
        ((topAxesSpan C k)ᗮ.starProjection_apply_mem (toLp 2 fun b => Z b j))
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [Zp, mulVec, dotProduct, mul_comm] using h
    rw [grm_eq_smul, smul_mulVec, ← mulVec_mulVec, hT, mulVec_zero, smul_zero]

end Domains.Biology.StatisticalGenetics.PCSelect
