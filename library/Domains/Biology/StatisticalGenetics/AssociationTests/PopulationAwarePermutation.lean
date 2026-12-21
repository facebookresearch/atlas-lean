/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.BOLTLMM
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Population-aware permutations in linear mixed models

* `Domains.Biology.StatisticalGenetics.PopulationAwarePermutation.permute_eq`: permuting the
  phenotypes and the covariance of a linear mixed model by a permutation is equivalent to
  permuting the rows of the fixed-effects matrix by its inverse.
* `Domains.Biology.StatisticalGenetics.PopulationAwarePermutation.exists_V_eq`: every model has a
  permuted model.
* `Domains.Biology.StatisticalGenetics.PopulationAwarePermutation.transpose_fromCols_mul_mul`:
  the block form of $X^{\top} A X$ for $X = [Z, s]$ and symmetric $A$.
-/

public section

namespace Domains.Biology.StatisticalGenetics.PopulationAwarePermutation

open Matrix MathlibExt.Biology.StatisticalGenetics.BOLTLMM

private lemma inv_eq {n : ℕ} (M M' : Model n) (τ : Equiv.Perm (Fin n))
    (hV : M'.V = τ.permMatrix ℝ * M.V * (τ.permMatrix ℝ)ᵀ) :
    M'.V⁻¹ = τ.permMatrix ℝ * M.V⁻¹ * (τ.permMatrix ℝ)ᵀ := by
  have hdet : IsUnit M.V.det := (Matrix.isUnit_iff_isUnit_det _).mp M.posDef_V.isUnit
  have hPP : τ.permMatrix ℝ * (τ.permMatrix ℝ)ᵀ = 1 := by
    rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  have hPtP : (τ.permMatrix ℝ)ᵀ * τ.permMatrix ℝ = 1 := by
    rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  rw [hV]
  refine Matrix.inv_eq_left_inv ?_
  calc τ.permMatrix ℝ * M.V⁻¹ * (τ.permMatrix ℝ)ᵀ * (τ.permMatrix ℝ * M.V * (τ.permMatrix ℝ)ᵀ)
      = τ.permMatrix ℝ * M.V⁻¹ * ((τ.permMatrix ℝ)ᵀ * τ.permMatrix ℝ) * M.V *
          (τ.permMatrix ℝ)ᵀ := by simp only [Matrix.mul_assoc]
    _ = τ.permMatrix ℝ * (M.V⁻¹ * M.V) * (τ.permMatrix ℝ)ᵀ := by
        rw [hPtP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hdet, Matrix.mul_one, hPP]

private lemma logLik_eq {n : ℕ} (M M' : Model n) (τ : Equiv.Perm (Fin n))
    (hV : M'.V = τ.permMatrix ℝ * M.V * (τ.permMatrix ℝ)ᵀ) (y μ : Fin n → ℝ) :
    M'.logLik (τ.permMatrix ℝ *ᵥ y) μ = M.logLik y ((τ.permMatrix ℝ)ᵀ *ᵥ μ) := by
  have hPP : τ.permMatrix ℝ * (τ.permMatrix ℝ)ᵀ = 1 := by
    rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  have hPtP : (τ.permMatrix ℝ)ᵀ * τ.permMatrix ℝ = 1 := by
    rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  have hμ : μ = τ.permMatrix ℝ *ᵥ ((τ.permMatrix ℝ)ᵀ *ᵥ μ) := by
    rw [mulVec_mulVec, hPP, one_mulVec]
  have hq : (τ.permMatrix ℝ *ᵥ y - μ) ⬝ᵥ (M'.V⁻¹ *ᵥ (τ.permMatrix ℝ *ᵥ y - μ)) =
      (y - (τ.permMatrix ℝ)ᵀ *ᵥ μ) ⬝ᵥ (M.V⁻¹ *ᵥ (y - (τ.permMatrix ℝ)ᵀ *ᵥ μ)) := by
    conv_lhs => rw [hμ, ← mulVec_sub, inv_eq M M' τ hV]
    rw [mulVec_mulVec, Matrix.mul_assoc, hPtP, Matrix.mul_one, ← mulVec_mulVec,
      permMatrix_mulVec, permMatrix_mulVec, comp_equiv_dotProduct_comp_equiv]
  have hdet : M'.V.det = M.V.det := by
    rw [hV, det_mul, det_mul, mul_right_comm, ← det_mul, hPP, det_one, one_mul]
  simp only [Model.logLik, hdet, hq]

/-- **Population-aware permutations in linear mixed models.** Consider the linear mixed model
$y = X\beta + u + \epsilon$ for $n$ phenotypes $y \in \mathbb{R}^n$ and a fixed-effects matrix
$X \in \mathbb{R}^{n \times p}$, with $u \sim N(0, \sigma_g^2 K)$ and
$\epsilon \sim N(0, \sigma_e^2 I)$, so that $y \sim N(X\beta, V)$ with
$V = \sigma_g^2 K + \sigma_e^2 I$; here $K$ is a positive semidefinite genetic similarity matrix,
$\sigma_g^2 \ge 0$ and $\sigma_e^2 > 0$. Let $\tau$ be a permutation of $\{1, \dots, n\}$ with
permutation matrix $P_\tau$, so that $(P_\tau y)_i = y_{\tau(i)}$, and let $V'$ be the covariance of
a second such model with $V' = P_\tau V P_\tau^{\top}$. Write $\log N(y \mid \mu, V)$ for the
Gaussian log-likelihood
$-\tfrac12\bigl(n \log 2\pi + \log \det V + (y - \mu)^{\top} V^{-1} (y - \mu)\bigr)$,
$\hat\beta(X, y, V) = (X^{\top} V^{-1} X)^{-1} X^{\top} V^{-1} y$ for the generalized least-squares
estimate of $\beta$, and, for a SNP genotype vector $x \in \mathbb{R}^n$ and the matrix
$R = V^{-1} - V^{-1} X (X^{\top} V^{-1} X)^{-1} X^{\top} V^{-1}$, write
$\ell(\gamma) = \sup_\beta \log N(y \mid X\beta + \gamma x, V)$ for the profile log-likelihood of
the SNP effect $\gamma$ and $T = (x^{\top} R y)^2 / (x^{\top} R x)$ for the score statistic.
Then permuting $y \mapsto P_\tau y$ and $V \mapsto V' = P_\tau V P_\tau^{\top}$ is equivalent to
permuting the rows of the fixed-effects matrix by $\tau^{-1}$, $X \mapsto P_\tau^{\top} X$ and
$x \mapsto P_\tau^{\top} x$, and leaving $y$ and $V$ unchanged:

1. $\log N(P_\tau y \mid X\beta, V') = \log N(y \mid P_\tau^{\top} X \beta, V)$ for every
   $\beta \in \mathbb{R}^p$;
2. $\hat\beta(X, P_\tau y, V') = \hat\beta(P_\tau^{\top} X, y, V)$;
3. the profile log-likelihoods coincide for every SNP $x$ and every $\gamma \in \mathbb{R}$;
4. the score statistics coincide for every SNP $x$.

A matrix inverse is read as $0$ where it does not exist, so items 2 and 4 hold without a rank
condition on $X$, and a score statistic with denominator $0$ is $0$.

Source: as stated on the repository page [Population-aware permutations in linear mixed
models](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/population-aware-permutation-thresholds/population-aware-permutations-in-linear-mixed-models.md),
which credits [M. John, A. Korte, M. Todesco and D. G. Grimm, *Population-aware permutation-based
significance thresholds for genome-wide association studies* (Section 2, Eq. 1, Lemma 1 and
Lemma 2)][john2024populationaware] (not read; unverified) -/
theorem permute_eq {n p : ℕ} (M M' : Model n) (τ : Equiv.Perm (Fin n))
    (hV : M'.V = τ.permMatrix ℝ * M.V * (τ.permMatrix ℝ)ᵀ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) :
    (∀ β : Fin p → ℝ, M'.logLik (τ.permMatrix ℝ *ᵥ y) (X *ᵥ β) =
      M.logLik y (((τ.permMatrix ℝ)ᵀ * X) *ᵥ β)) ∧
    M'.gls X (τ.permMatrix ℝ *ᵥ y) = M.gls ((τ.permMatrix ℝ)ᵀ * X) y ∧
    (∀ (x : Fin n → ℝ) (γ : ℝ), M'.profileLogLik X x (τ.permMatrix ℝ *ᵥ y) γ =
      M.profileLogLik ((τ.permMatrix ℝ)ᵀ * X) ((τ.permMatrix ℝ)ᵀ *ᵥ x) y γ) ∧
    ∀ x : Fin n → ℝ, M'.scoreStat X x (τ.permMatrix ℝ *ᵥ y) =
      M.scoreStat ((τ.permMatrix ℝ)ᵀ * X) ((τ.permMatrix ℝ)ᵀ *ᵥ x) y := by
  have hPtP : (τ.permMatrix ℝ)ᵀ * τ.permMatrix ℝ = 1 := by
    rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  refine ⟨fun β => ?_, ?_, fun x γ => ?_, fun x => ?_⟩
  · rw [logLik_eq M M' τ hV, mulVec_mulVec]
  · simp only [Model.gls, inv_eq M M' τ hV, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, mulVec_mulVec, hPtP, Matrix.mul_one]
  · simp only [Model.profileLogLik, logLik_eq M M' τ hV, mulVec_add, mulVec_smul, mulVec_mulVec]
  · have hproj : M'.proj X =
        τ.permMatrix ℝ * M.proj ((τ.permMatrix ℝ)ᵀ * X) * (τ.permMatrix ℝ)ᵀ := by
      simp only [Model.proj, inv_eq M M' τ hV, transpose_mul, transpose_transpose,
        Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    simp only [Model.scoreStat, hproj, ← mulVec_mulVec]
    rw [dotProduct_mulVec x (τ.permMatrix ℝ), dotProduct_mulVec x (τ.permMatrix ℝ),
      ← mulVec_transpose, mulVec_mulVec y, hPtP, one_mulVec]

/-- **Every linear mixed model has a permuted model.** Let $K$ be a positive semidefinite
genetic similarity matrix on $n$ individuals, $\sigma_g^2 \ge 0$ and $\sigma_e^2 > 0$, with
covariance $V = \sigma_g^2 K + \sigma_e^2 I$, and let $\tau$ be a permutation of
$\{1, \dots, n\}$ with permutation matrix $P_\tau$. Then the model with genetic similarity matrix
$P_\tau K P_\tau^{\top}$, which is positive semidefinite, and the same variances has covariance
$P_\tau V P_\tau^{\top}$.

Source: derived here. -/
theorem exists_V_eq {n : ℕ} (M : Model n) (τ : Equiv.Perm (Fin n)) :
    ∃ M' : Model n, M'.K = τ.permMatrix ℝ * M.K * (τ.permMatrix ℝ)ᵀ ∧ M'.σg2 = M.σg2 ∧
      M'.σe2 = M.σe2 ∧ M'.V = τ.permMatrix ℝ * M.V * (τ.permMatrix ℝ)ᵀ := by
  have hK : (τ.permMatrix ℝ * M.K * (τ.permMatrix ℝ)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      M.posSemidef_K.mul_mul_conjTranspose_same (τ.permMatrix ℝ)
  have hPP : τ.permMatrix ℝ * (τ.permMatrix ℝ)ᵀ = 1 := by
    rw [transpose_permMatrix, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  refine ⟨⟨_, M.σg2, M.σe2, hK, M.σg2_nonneg, M.σe2_pos⟩, rfl, rfl, rfl, ?_⟩
  simp only [Model.V, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hPP]

/-- **The block form of $X^{\top} A X$.** Let $Z \in \mathbb{R}^{n \times q}$ be a matrix of
covariates, $s \in \mathbb{R}^n$ a SNP genotype vector and $X = [Z, s]$ the fixed-effects matrix
whose columns are those of $Z$ followed by $s$. For every symmetric $A \in \mathbb{R}^{n \times n}$,

$$
X^{\top} A X = \begin{pmatrix} Z^{\top} A Z & Z^{\top} A s \\ (Z^{\top} A s)^{\top} &
s^{\top} A s \end{pmatrix},
$$

where $Z^{\top} A s$ is a column with $q$ entries and $s^{\top} A s$ is a $1 \times 1$ block.

Source: as stated on the repository page [Population-aware permutations in linear mixed
models](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/statistical-genetics/association-tests/population-aware-permutation-thresholds/population-aware-permutations-in-linear-mixed-models.md),
which credits [M. John, A. Korte, M. Todesco and D. G. Grimm, *Population-aware permutation-based
significance thresholds for genome-wide association studies* (Section 2, Eq. 1, Lemma 1 and
Lemma 2)][john2024populationaware] (not read; unverified) -/
theorem transpose_fromCols_mul_mul {n q : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ) (s : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) :
    (fromCols Z (replicateCol Unit s))ᵀ * A * fromCols Z (replicateCol Unit s) =
      fromBlocks (Zᵀ * A * Z) (replicateCol Unit (Zᵀ *ᵥ (A *ᵥ s)))
        (replicateCol Unit (Zᵀ *ᵥ (A *ᵥ s)))ᵀ (of fun _ _ => s ⬝ᵥ (A *ᵥ s)) := by
  rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]
  congr 1
  · rw [replicateCol_mulVec, replicateCol_mulVec, Matrix.mul_assoc]
  · rw [replicateCol_mulVec, replicateCol_mulVec, transpose_mul, transpose_mul, hA,
      transpose_transpose, Matrix.mul_assoc]
  · ext i j
    simp only [Matrix.mul_apply, transpose_apply, replicateCol_apply, of_apply, dotProduct,
      mulVec, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    simp only [mul_assoc, Finset.mul_sum]

end Domains.Biology.StatisticalGenetics.PopulationAwarePermutation
