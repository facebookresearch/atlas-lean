/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import MathlibExt.Probability.Statistics.EstimationRisk
public import MathlibExt.Probability.Statistics.LinearModel.Sampling
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Corrected population correction in genome-wide association studies

The tested variant enters the regression but not the principal component analysis. The design of
the regression is `[x, A]`, where `x` is the tested variant and the columns of `A` are the first
`k` left singular vectors of the matrix of the remaining variants.

## Main results

* `WantedExt.Biology.StatisticalGenetics.cpc_bias_variance`: the bias and the variance of the
  ordinary least-squares coefficient of `x`, for a fixed genotype matrix whose columns have sum
  zero and Euclidean norm one, errors `N(0, σ² I)`, a compact singular value decomposition
  `U diag(s) Vᵀ` of the remaining variants with positive, strictly decreasing singular values, and
  `D = xᵀ x - ‖xᵀ A‖² > 0`.

## Proof outline

Let `w = x - A Aᵀ x`. Since `A` has orthonormal columns, `Aᵀ w = 0` and `xᵀ w = D`. Hence
the columns of `[x, A]` are linearly independent, and the first row of the ordinary least-squares
matrix is `w / D`. The mean of the response is `β₁ x + U γ`, and `wᵀ U_j` is zero for `j ≤ k` and
`xᵀ U_j` for `j > k`, which gives the bias. The first diagonal entry of the inverse Gram matrix is
`1 / D`, which gives the variance. The proof does not use the normalisation of the columns, the
orthonormality of the columns of `V`, or the order and the sign of the singular values.

## References

* [The Tien Mai and Pierre Alquier, *Understanding the population structure correction
  regression* (§§2.1, 2.3–2.4, Theorem 1, §3.2 and Appendix A.1, (9))][MaiAlquier2021CPC]
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics
open MathlibExt.Probability.Statistics.LinearModel

/-! ### The design with one regressor and orthonormal covariates -/

section Design

variable {n k : ℕ} {x : Fin n → ℝ} {A : Matrix (Fin n) (Fin k) ℝ}

/-- The design matrix `[x, A]` with first column `x`. -/
private def design (x : Fin n → ℝ) (A : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n) (Fin (k + 1)) ℝ :=
  Matrix.of fun i => Fin.cons (x i) (A i)

/-- The residual `x - A Aᵀ x` of `x` after projection on orthonormal columns `A`. -/
private def resid (x : Fin n → ℝ) (A : Matrix (Fin n) (Fin k) ℝ) : Fin n → ℝ :=
  x - A *ᵥ (x ᵥ* A)

private theorem design_mulVec_cons (a : ℝ) (v : Fin k → ℝ) :
    design x A *ᵥ (Fin.cons a v : Fin (k + 1) → ℝ) = a • x + A *ᵥ v := by
  ext i
  simp [design, mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]

private theorem design_transpose_mulVec (y : Fin n → ℝ) :
    (design x A)ᵀ *ᵥ y = Fin.cons (x ⬝ᵥ y) (Aᵀ *ᵥ y) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [design, mulVec, dotProduct]

/-- If `A` has orthonormal columns, then `Aᵀ (x - A Aᵀ x) = 0`. -/
private theorem transpose_mulVec_resid (hA : Aᵀ * A = 1) : Aᵀ *ᵥ resid x A = 0 := by
  rw [resid, mulVec_sub, mulVec_mulVec, hA, one_mulVec, mulVec_transpose, sub_self]

/-- `x ⬝ (x - A Aᵀ x) = x ⬝ x - ‖Aᵀ x‖²`. -/
private theorem dotProduct_resid :
    x ⬝ᵥ resid x A = x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A) := by
  rw [resid, dotProduct_sub, dotProduct_mulVec]

/-- If `A` has orthonormal columns and `x ⬝ (x - A Aᵀ x) > 0`, the Gram matrix of `[x, A]` is
invertible. -/
private theorem isUnit_gram_design (hA : Aᵀ * A = 1) (hD : 0 < x ⬝ᵥ resid x A) :
    IsUnit ((design x A)ᵀ * design x A) := by
  have hinj : Function.Injective (design x A).mulVec := by
    rw [← coe_mulVecLin, injective_iff_map_eq_zero]
    intro v hv
    rw [mulVecLin_apply, ← Fin.cons_self_tail v, design_mulVec_cons] at hv
    have h0 : v 0 = 0 := by
      have h := congrArg (resid x A ⬝ᵥ ·) hv
      simp only [dotProduct_add, dotProduct_smul, dotProduct_mulVec, dotProduct_zero,
        ← mulVec_transpose, transpose_mulVec_resid hA, zero_dotProduct, add_zero, smul_eq_mul,
        dotProduct_comm (resid x A) x] at h
      exact (mul_eq_zero.mp h).resolve_right hD.ne'
    have h1 : Fin.tail v = 0 := by
      have h := congrArg (Aᵀ *ᵥ ·) hv
      simpa only [h0, zero_smul, zero_add, mulVec_mulVec, hA, one_mulVec, mulVec_zero] using h
    rw [← Fin.cons_self_tail v, h0, h1]
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (PosDef.conjTranspose_mul_self _ hinj).isUnit

/-- The first column of the inverse Gram matrix of `[x, A]` is `(1, -Aᵀ x) / D`, where
`D = x ⬝ (x - A Aᵀ x) > 0` and `A` has orthonormal columns. -/
private theorem inv_gram_design_mulVec_single (hA : Aᵀ * A = 1) (hD : 0 < x ⬝ᵥ resid x A) :
    ((design x A)ᵀ * design x A)⁻¹ *ᵥ Pi.single 0 1 =
      (x ⬝ᵥ resid x A)⁻¹ • (Fin.cons 1 (-(x ᵥ* A)) : Fin (k + 1) → ℝ) := by
  have hG := isUnit_gram_design hA hD
  have hw : design x A *ᵥ (Fin.cons 1 (-(x ᵥ* A)) : Fin (k + 1) → ℝ) = resid x A := by
    rw [design_mulVec_cons, one_smul, mulVec_neg, resid, sub_eq_add_neg]
  have h : ((design x A)ᵀ * design x A) *ᵥ
      ((x ⬝ᵥ resid x A)⁻¹ • (Fin.cons 1 (-(x ᵥ* A)) : Fin (k + 1) → ℝ)) = Pi.single 0 1 := by
    rw [mulVec_smul, ← mulVec_mulVec, hw, design_transpose_mulVec, transpose_mulVec_resid hA]
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [hD.ne']
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hG), one_mulVec]

/-- The first ordinary least-squares coefficient on `[x, A]` is `(x - A Aᵀ x) ⬝ y / D`, where
`D = x ⬝ (x - A Aᵀ x) > 0` and `A` has orthonormal columns. -/
private theorem olsEstimator_design_zero (hA : Aᵀ * A = 1) (hD : 0 < x ⬝ᵥ resid x A)
    (y : Fin n → ℝ) :
    olsEstimator (design x A) y 0 = resid x A ⬝ᵥ y / (x ⬝ᵥ resid x A) := by
  have hsymm : (((design x A)ᵀ * design x A)⁻¹)ᵀ = ((design x A)ᵀ * design x A)⁻¹ := by
    rw [transpose_nonsing_inv, transpose_mul, transpose_transpose]
  rw [← single_one_dotProduct 0 (olsEstimator (design x A) y), olsEstimator, olsMatrix_eq,
    ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hsymm,
    inv_gram_design_mulVec_single hA hD, design_transpose_mulVec, smul_dotProduct, smul_eq_mul,
    div_eq_inv_mul]
  congr 1
  rw [resid, sub_dotProduct, dotProduct_comm (A *ᵥ _), dotProduct_mulVec, mulVec_transpose,
    dotProduct_comm (y ᵥ* A)]
  simp [dotProduct, Fin.sum_univ_succ, sub_eq_add_neg]

/-- The first diagonal entry of the inverse Gram matrix of `[x, A]` is `1 / D`, where
`D = x ⬝ (x - A Aᵀ x) > 0` and `A` has orthonormal columns. -/
private theorem inv_gram_design_zero_zero (hA : Aᵀ * A = 1) (hD : 0 < x ⬝ᵥ resid x A) :
    ((design x A)ᵀ * design x A)⁻¹ 0 0 = (x ⬝ᵥ resid x A)⁻¹ := by
  have h := congrFun (inv_gram_design_mulVec_single hA hD) 0
  simpa using h

end Design

/-- If `U` has orthonormal columns and `A` consists of its first `k` columns, then
`(x - A Aᵀ x) ⬝ U_j` is zero for `j < k` and `x ⬝ U_j` otherwise (indices from zero). -/
private theorem resid_dotProduct_col {n r k : ℕ} (hk : k ≤ r) {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (x : Fin n → ℝ) (j : Fin r) :
    resid x (U.submatrix id (Fin.castLE hk)) ⬝ᵥ U.col j =
      if k ≤ j.val then x ⬝ᵥ U.col j else 0 := by
  have horth (i : Fin k) : (U.submatrix id (Fin.castLE hk)).col i ⬝ᵥ U.col j =
      if Fin.castLE hk i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using congrFun₂ hU (Fin.castLE hk i) j
  have hsum : (U.submatrix id (Fin.castLE hk) *ᵥ (x ᵥ* U.submatrix id (Fin.castLE hk))) ⬝ᵥ
      U.col j = ∑ i : Fin k, (x ⬝ᵥ U.col (Fin.castLE hk i)) *
        if Fin.castLE hk i = j then 1 else 0 := by
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← horth i, dotProduct_comm _ (U.col j)]
    rfl
  rw [resid, sub_dotProduct, hsum]
  split_ifs with hj
  · rw [Finset.sum_eq_zero, sub_zero]
    intro i _
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact absurd i.isLt (not_lt.mpr hj)
  · rw [Finset.sum_eq_single (⟨j.val, not_le.mp hj⟩ : Fin k)]
    · simp
    · intro i _ hi
      rw [ite_eq_right, mul_zero]
      rintro rfl
      exact hi rfl
    · simp

/-- The coordinates of a centred Gaussian vector with covariance `σ² I` are square-integrable. -/
private theorem memLp_noise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {σ : ℝ}
    {ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) μ)
    (i : Fin n) : MemLp (fun ω => (ε ω).ofLp i) 2 μ :=
  hε.memLp_comp <| (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' IsGaussian.memLp_two_id

/-- The coordinates of a centred Gaussian vector with covariance `σ² I` have mean zero. -/
private theorem integral_noise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {σ : ℝ}
    {ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) μ)
    (i : Fin n) : ∫ ω, (ε ω).ofLp i ∂μ = 0 := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hε.hasGaussianLaw.integrable
  rw [hε.integral_eq, integral_id_multivariateGaussian, map_zero] at h
  exact h

/-- The coordinates of a centred Gaussian vector with covariance `σ² I` are uncorrelated and have
variance `σ²`. -/
private theorem covariance_noise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {σ : ℝ}
    {ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) μ)
    (i j : Fin n) :
    cov[fun ω => (ε ω).ofLp i, fun ω => (ε ω).ofLp j; μ] = if i = j then σ ^ 2 else 0 := by
  rw [hε.covariance_fun_comp (f := fun e : EuclideanSpace ℝ (Fin n) => e.ofLp i)
    (g := fun e : EuclideanSpace ℝ (Fin n) => e.ofLp j) (by fun_prop) (by fun_prop),
    covariance_eval_multivariateGaussian (PosSemidef.one.smul (sq_nonneg σ))]
  simp [Matrix.one_apply]

/-- **Bias and variance of corrected population correction (CPC).** On a probability space let
$Y=X\beta+\varepsilon$, where $X$ is a fixed real matrix with $n$ rows and $p+1$ columns,
each of sum zero and Euclidean norm one, $\beta\in\mathbb R^{p+1}$ is fixed and
$\varepsilon\sim N(0,\sigma^2 I_n)$ for real $\sigma$. Write $x$ for the first column and
$X_{(-1)}=U\operatorname{diag}(s)V^\top$ for the compact SVD after deleting it: $U,V$ have
$r$ orthonormal columns each, where $r$ is the rank of $X_{(-1)}$, and the singular values
are strictly decreasing and positive. Set
$\gamma=\operatorname{diag}(s)V^\top\beta_{(-1)}$, dropping the first coefficient as well.

For $0\le k\le r$, let $A=U_{1:k}$ and assume $D=x^\top x-\|x^\top A\|_2^2>0$.
Let $\hat\alpha$ be the coefficient of $x$ in the ordinary least-squares fit of $Y$ on
$[x,A]$ without an intercept. Then its bias $\mathbb E[\hat\alpha]-\beta_1$ is
$\sum_{j=k+1}^r (x^\top U_{\cdot j})\gamma_j/D$, and its variance is $\sigma^2/D$.
The sum is zero when $k=r$; when $k=0$ the fit uses only $x$.

Source: [The Tien Mai and Pierre Alquier, *Understanding the population structure correction
regression* (§§2.1, 2.3–2.4, Theorem 1, §3.2 and Appendix A.1, (9))][MaiAlquier2021CPC]. -/
theorem cpc_bias_variance {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {n p r k : ℕ} (X : Matrix (Fin n) (Fin (p + 1)) ℝ) (β : Fin (p + 1) → ℝ)
    (σ : ℝ) (ε : Ω → EuclideanSpace ℝ (Fin n))
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) μ)
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin p) (Fin r) ℝ) (s : Fin r → ℝ)
    (hk : k ≤ r) :
    (∀ j, ∑ i, X i j = 0) → (∀ j, X.col j ⬝ᵥ X.col j = 1) →
    Uᵀ * U = 1 → Vᵀ * V = 1 → StrictAnti s → (∀ j, 0 < s j) →
    X.submatrix id Fin.succ = U * diagonal s * Vᵀ →
    let x := X.col 0
    let A := U.submatrix id (Fin.castLE hk)
    let D := x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A)
    0 < D →
    let γ := (diagonal s * Vᵀ) *ᵥ (β ∘ Fin.succ)
    let Z : Matrix (Fin n) (Fin (k + 1)) ℝ := Matrix.of fun i => Fin.cons (x i) (A i)
    let Y := fun ω => WithLp.toLp 2 (X *ᵥ β) + ε ω
    let αhat := fun ω => olsEstimator Z (Y ω).ofLp 0
    have hα : Integrable αhat (μ : Measure Ω) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).integrable_comp <|
        (olsMatrix Z).toEuclideanLin.toContinuousLinearMap.integrable_comp <|
          (integrable_const (WithLp.toLp 2 (X *ᵥ β))).add hε.hasGaussianLaw.integrable
    EstimationRisk.bias αhat μ (β 0) hα =
      (∑ j : Fin r with k ≤ j.val, (x ⬝ᵥ U.col j) * γ j) / D ∧
    variance αhat μ = σ ^ 2 / D := by
  intro _ _ hU _ _ _ hX x A D hD γ Z Y αhat hα
  have := hε.isProbabilityMeasure
  have hA : Aᵀ * A = 1 := by
    ext i j
    simpa [A, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
      congrFun₂ hU (Fin.castLE hk i) (Fin.castLE hk j)
  have hDr : D = x ⬝ᵥ resid x A := dotProduct_resid.symm
  rw [hDr] at hD
  have hmean : X *ᵥ β = β 0 • x + U *ᵥ γ := by
    have hXβ : X *ᵥ β = β 0 • x + X.submatrix id Fin.succ *ᵥ (β ∘ Fin.succ) := by
      ext i
      simp [x, mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]
    rw [hXβ, hX, Matrix.mul_assoc, ← mulVec_mulVec]
  have hbias : resid x A ⬝ᵥ (X *ᵥ β) =
      β 0 * D + ∑ j : Fin r with k ≤ j.val, (x ⬝ᵥ U.col j) * γ j := by
    have hUγ : resid x A ⬝ᵥ (U *ᵥ γ) = ∑ j, (resid x A ⬝ᵥ U.col j) * γ j := by
      rw [dotProduct_mulVec]
      rfl
    rw [hmean, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm _ x, ← hDr, hUγ,
      Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [resid_dotProduct_col hk hU, ite_mul, zero_mul]
  have hG := isUnit_gram_design hA hD
  have hD0 : D ≠ 0 := by
    rw [hDr]
    exact hD.ne'
  let noise : Ω → ℝ := fun ω => olsEstimator (design x A) (design x A *ᵥ 0 + (ε ω).ofLp) 0
  have hsplit : αhat = fun ω => (β 0 * D + ∑ j : Fin r with k ≤ j.val, (x ⬝ᵥ U.col j) * γ j) / D +
      noise ω := by
    funext ω
    change olsEstimator (design x A) (X *ᵥ β + (ε ω).ofLp) 0 = _
    rw [← hbias, hDr, ← olsEstimator_design_zero hA hD]
    simp only [noise, mulVec_zero, zero_add, olsEstimator, mulVec_add, Pi.add_apply]
  have hnoise : Integrable noise (μ : Measure Ω) := by
    have h := hα.sub (integrable_const
      ((β 0 * D + ∑ j : Fin r with k ≤ j.val, (x ⬝ᵥ U.col j) * γ j) / D))
    rw [hsplit] at h
    simpa [Pi.sub_def] using h
  constructor
  · have hzero : ∫ ω, noise ω ∂(μ : Measure Ω) = 0 :=
      integral_olsEstimator_apply hG 0
        (fun i => (memLp_noise hε i).integrable one_le_two) (integral_noise hε) 0
    rw [EstimationRisk.bias_eq_integral, hsplit, integral_add (integrable_const _) hnoise, hzero,
      integral_const, probReal_univ, one_smul, add_zero, add_div, mul_div_cancel_right₀ _ hD0,
      add_sub_cancel_left]
  · have hcov : cov[noise, noise; μ] = σ ^ 2 * ((design x A)ᵀ * design x A)⁻¹ 0 0 :=
      covariance_olsEstimator hG 0 σ (memLp_noise hε) (covariance_noise hε) 0 0
    rw [← covariance_self hα.aemeasurable, hsplit, covariance_const_add_left hnoise,
      covariance_const_add_right hnoise, hcov, inv_gram_design_zero_zero hA hD, hDr, div_eq_mul_inv]

end WantedExt.Biology.StatisticalGenetics
