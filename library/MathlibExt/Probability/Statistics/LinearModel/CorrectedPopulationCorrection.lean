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

The tested variant enters the regression but not the principal component analysis.
This module proves the exact finite-sample bias and variance of the ordinary least-squares
coefficient on the tested variant when regressing on `[x, U_{1:k}]`.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics

open Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics
open MathlibExt.Probability.Statistics.LinearModel
open scoped BigOperators RealInnerProductSpace

-- The first `k` columns of a matrix with orthonormal columns are orthonormal.
private lemma submatrix_transpose_mul_self {n r k : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hk : k ≤ r) :
    (U.submatrix id (Fin.castLE hk))ᵀ * U.submatrix id (Fin.castLE hk) = 1 := by
  ext i j
  have hij := congrFun (congrFun hU (Fin.castLE hk i)) (Fin.castLE hk j)
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using hij

-- If `A` has orthonormal columns and `D = xᵀ x - (xᵀ A)ᵀ (xᵀ A) > 0`, then the first
-- coefficient of the OLS fit of `y` on `[x, A]` is `qᵀ y` where `q = D⁻¹ (x - A (Aᵀ x))`.
private lemma olsEstimator_cons_zero {n k : ℕ} {x : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : Aᵀ * A = 1) (hD : 0 < x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A)) (y : Fin n → ℝ) :
    let a := x ᵥ* A
    let D := x ⬝ᵥ x - a ⬝ᵥ a
    let Z : Matrix (Fin n) (Fin (k + 1)) ℝ := Matrix.of fun i => Fin.cons (x i) (A i)
    olsEstimator Z y 0 = (D⁻¹ • (x - A *ᵥ a)) ⬝ᵥ y := by
  intro a D Z
  have hDne : D ≠ 0 := hD.ne'
  have hZ00 : (Zᵀ * Z) 0 0 = x ⬝ᵥ x := by
    simp [Z, Matrix.mul_apply, dotProduct]
    rfl
  have hZ0j : ∀ j : Fin k, (Zᵀ * Z) 0 j.succ = a j := by
    intro j
    simp [Z, a, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rfl
  have hZi0 : ∀ i : Fin k, (Zᵀ * Z) i.succ 0 = a i := by
    intro i
    simp [Z, a, Matrix.mul_apply, Matrix.vecMul, dotProduct, mul_comm]
    rfl
  have hZij : ∀ i j : Fin k, (Zᵀ * Z) i.succ j.succ = if i = j then (1 : ℝ) else 0 := by
    intro i j
    have hij := congrFun (congrFun hA i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hij
    simpa [Z, Matrix.mul_apply, Matrix.transpose_apply, Function.swap] using hij
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of <| Fin.cons
      (Fin.cons D⁻¹ (fun j => -(D⁻¹ * a j)))
      (fun i => Fin.cons (-(D⁻¹ * a i)) (fun j => (if i = j then 1 else 0) + D⁻¹ * a i * a j))
  have hmul : (Zᵀ * Z) * M = 1 := by
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i => ?_) r <;> refine Fin.cases ?_ (fun j => ?_) c
    · rw [hZ00, Matrix.one_apply_eq]
      simp_rw [hZ0j]
      simp only [M, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
      have hsum : ∑ x_1 : Fin k, a x_1 * -(D⁻¹ * a x_1) = -(D⁻¹ * (a ⬝ᵥ a)) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [hsum]
      change x ⬝ᵥ x * D⁻¹ + -(D⁻¹ * (a ⬝ᵥ a)) = 1
      have : x ⬝ᵥ x * D⁻¹ + -(D⁻¹ * (a ⬝ᵥ a)) = D⁻¹ * D := by dsimp only [D]; ring
      rw [this, inv_mul_cancel₀ hDne]
    · rw [hZ00]
      simp_rw [hZ0j]
      rw [Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]
      simp only [M, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_add,
        Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      have hsum : ∑ t : Fin k, a t * (D⁻¹ * a t * a j) = D⁻¹ * (a ⬝ᵥ a) * a j := by
        simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [hsum]
      have halg : x ⬝ᵥ x * -(D⁻¹ * a j) + (a j + D⁻¹ * (a ⬝ᵥ a) * a j) =
          a j * (1 - D⁻¹ * D) := by dsimp only [D]; ring
      rw [halg, inv_mul_cancel₀ hDne, sub_self, mul_zero]
    · rw [hZi0]
      simp_rw [hZij]
      rw [Matrix.one_apply_ne (Fin.succ_ne_zero i)]
      simp only [M, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    · rw [hZi0]
      simp_rw [hZij]
      simp only [M, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.one_apply, Fin.succ_inj]
      ring
  have hinv : (Zᵀ * Z)⁻¹ = M := Matrix.inv_eq_right_inv hmul
  rw [olsEstimator, olsMatrix_eq, hinv, ← Matrix.mulVec_mulVec]
  change (M *ᵥ (Zᵀ *ᵥ y)) 0 = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [M, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
  have h0 : (Zᵀ *ᵥ y) 0 = x ⬝ᵥ y := by simp [Z, Matrix.mulVec, dotProduct]
  have hs : ∀ j : Fin k, (Zᵀ *ᵥ y) j.succ = (Aᵀ *ᵥ y) j := by
    intro j; simp [Z, Matrix.mulVec, dotProduct]
  rw [h0]
  simp_rw [hs]
  have hsum : ∑ j : Fin k, -(D⁻¹ * a j) * (Aᵀ *ᵥ y) j =
      -(D⁻¹ * ((A *ᵥ a) ⬝ᵥ y)) := by
    have htr : (A *ᵥ a) ⬝ᵥ y = a ⬝ᵥ (Aᵀ *ᵥ y) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [htr]
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, smul_dotProduct, smul_eq_mul, sub_dotProduct]
  ring

-- The vector `q = D⁻¹ • (x - A (x ᵥ* A))` satisfies `q ⬝ᵥ q = D⁻¹`
-- when `Aᵀ * A = 1`.
private lemma dotProduct_proj_self {n k : ℕ} {x : Fin n → ℝ} {A : Matrix (Fin n) (Fin k) ℝ}
    (hA : Aᵀ * A = 1) (hD : 0 < x ⬝ᵥ x - (x ᵥ* A) ⬝ᵥ (x ᵥ* A)) :
    let a := x ᵥ* A
    let D := x ⬝ᵥ x - a ⬝ᵥ a
    (D⁻¹ • (x - A *ᵥ a)) ⬝ᵥ (D⁻¹ • (x - A *ᵥ a)) = D⁻¹ := by
  intro a D
  have hAx : (A *ᵥ a) ⬝ᵥ x = a ⬝ᵥ a := by
    rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
  have hAA : (A *ᵥ a) ⬝ᵥ (A *ᵥ a) = a ⬝ᵥ a := by
    calc
      (A *ᵥ a) ⬝ᵥ (A *ᵥ a) = a ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ a)) := by
        rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = a ⬝ᵥ ((Aᵀ * A) *ᵥ a) := by rw [Matrix.mulVec_mulVec]
      _ = a ⬝ᵥ a := by rw [hA, Matrix.one_mulVec]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, dotProduct_comm x (A *ᵥ a), hAx, hAA]
  have : x ⬝ᵥ x - a ⬝ᵥ a - (a ⬝ᵥ a - a ⬝ᵥ a) = D := by dsimp only [D]; ring
  rw [this, inv_mul_cancel₀ hD.ne', mul_one]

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

Among the design hypotheses, the proof uses only `Uᵀ * U = 1`,
`X.submatrix id Fin.succ = U * diagonal s * Vᵀ`, and `0 < D` (alongside `k ≤ r` and the Gaussian
noise law `hε`); the centering, unit-norm, `Vᵀ * V = 1`, and singular-value hypotheses are
retained from the statement. It also holds for every real `σ`, including `σ = 0` and `σ < 0`.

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
  intro _ _ hU _ _ _ hSVD x A D hD γ Z Y αhat hα
  let a : Fin k → ℝ := x ᵥ* A
  let q : Fin n → ℝ := D⁻¹ • (x - A *ᵥ a)
  have hA : Aᵀ * A = 1 := submatrix_transpose_mul_self hU hk
  have hα_eq : ∀ ω, αhat ω = q ⬝ᵥ (X *ᵥ β) + q ⬝ᵥ (ε ω).ofLp := by
    intro ω
    change olsEstimator Z (X *ᵥ β + (ε ω).ofLp) 0 =
      q ⬝ᵥ (X *ᵥ β) + q ⬝ᵥ (ε ω).ofLp
    rw [olsEstimator_cons_zero hA hD, dotProduct_add]
  have hq_x : q ⬝ᵥ x = 1 := by
    have hAx : (A *ᵥ a) ⬝ᵥ x = a ⬝ᵥ a := by
      rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
    dsimp only [q]
    rw [smul_dotProduct, smul_eq_mul, sub_dotProduct, hAx]
    exact inv_mul_cancel₀ hD.ne'
  have hq_Ucol : ∀ j : Fin r,
      q ⬝ᵥ U.col j = if k ≤ j.val then (x ⬝ᵥ U.col j) / D else 0 := by
    intro j
    have hAU : (A *ᵥ a) ⬝ᵥ U.col j = a ⬝ᵥ (Aᵀ *ᵥ U.col j) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have hAU_entry : ∀ i : Fin k,
        (Aᵀ *ᵥ U.col j) i = if Fin.castLE hk i = j then (1 : ℝ) else 0 := by
      intro i
      have hij := congrFun (congrFun hU (Fin.castLE hk i)) j
      rw [Matrix.mul_apply, Matrix.one_apply] at hij
      simpa [A, Matrix.mulVec, dotProduct] using hij
    dsimp only [q]
    rw [smul_dotProduct, smul_eq_mul, sub_dotProduct, hAU]
    split_ifs with hkj
    · have hzero : Aᵀ *ᵥ U.col j = 0 := by
        funext i
        rw [hAU_entry i, Pi.zero_apply]
        have hne : Fin.castLE hk i ≠ j := by
          intro heq
          have := congrArg Fin.val heq
          dsimp only [Fin.val_castLE] at this
          omega
        exact ite_eq_right hne
      rw [hzero, dotProduct_zero, sub_zero, div_eq_inv_mul]
    · let j0 : Fin k := ⟨j.val, Nat.lt_of_not_ge hkj⟩
      have hsingle : Aᵀ *ᵥ U.col j = Pi.single j0 (1 : ℝ) := by
        funext i
        rw [hAU_entry i, Pi.single_apply]
        have : Fin.castLE hk i = j ↔ i = j0 := by
          constructor
          · intro h; ext; simpa [j0] using congrArg Fin.val h
          · intro h; ext; simpa [j0] using congrArg Fin.val h
        simp [this]
      rw [hsingle, dotProduct_single, mul_one]
      have haj0 : a j0 = x ⬝ᵥ U.col j := by
        simp [a, A, Matrix.vecMul, dotProduct, j0]
      rw [haj0, sub_self, mul_zero]
  have hXβ : X *ᵥ β = β 0 • x + U *ᵥ γ := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    congr 1
    · simp [x, mul_comm]
    · have hsub : (X.submatrix id Fin.succ) *ᵥ (β ∘ Fin.succ) = U *ᵥ γ := by
        rw [hSVD, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      simpa [Matrix.mulVec, dotProduct] using congrFun hsub i
  have hdet : q ⬝ᵥ (X *ᵥ β) =
      β 0 + (∑ j : Fin r with k ≤ j.val, (x ⬝ᵥ U.col j) * γ j) / D := by
    rw [hXβ, dotProduct_add, dotProduct_smul, smul_eq_mul, hq_x, mul_one]
    congr 1
    have hqU : q ⬝ᵥ (U *ᵥ γ) = ∑ j : Fin r, (q ⬝ᵥ U.col j) * γ j := by
      rw [dotProduct_mulVec]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.vecMul, dotProduct, mul_comm]
    rw [hqU]
    simp_rw [hq_Ucol, ite_mul, zero_mul, ← Finset.sum_filter, div_mul_eq_mul_div]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  let qLp : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 q
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ qLp
  have hℓ_eq : ∀ ω, ℓ (ε ω) = q ⬝ᵥ (ε ω).ofLp := by
    intro ω
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hℓ_int : Integrable (fun ω => ℓ (ε ω)) (μ : Measure Ω) :=
    ℓ.integrable_comp hε.hasGaussianLaw.integrable
  have hmean : ∫ ω, ℓ (ε ω) ∂(μ : Measure Ω) = 0 := by
    rw [ℓ.integral_comp_comm hε.hasGaussianLaw.integrable]
    have hid : ∫ ω, ε ω ∂(μ : Measure Ω) = 0 := by
      have hm := integral_map hε.aemeasurable aestronglyMeasurable_id
      change ∫ v, v ∂((μ : Measure Ω).map ε) = ∫ ω, ε ω ∂(μ : Measure Ω) at hm
      rw [← hm, hε.map_eq]
      exact integral_id_multivariateGaussian'
    rw [hid, map_zero]
  constructor
  · rw [EstimationRisk.bias_eq_integral]
    have hα_int : ∫ ω, αhat ω ∂(μ : Measure Ω) = q ⬝ᵥ (X *ᵥ β) := by
      simp_rw [hα_eq, ← hℓ_eq]
      rw [integral_add (integrable_const _) hℓ_int, integral_const, probReal_univ, one_smul,
        hmean, add_zero]
    rw [hα_int, hdet]
    ring
  · have hfun : αhat = fun ω => q ⬝ᵥ (X *ᵥ β) + ℓ (ε ω) := by
      funext ω; rw [hα_eq ω, hℓ_eq ω]
    rw [hfun, variance_const_add (μ := (μ : Measure Ω)) hℓ_int.aestronglyMeasurable]
    have hvar_eq : variance (fun ω => ℓ (ε ω)) (μ : Measure Ω) =
        variance ℓ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
      have hmap := variance_map (μ := (μ : Measure Ω)) (X := ℓ) (Y := ε)
        ℓ.continuous.measurable.aemeasurable hε.aemeasurable
      rw [hε.map_eq] at hmap
      exact hmap.symm
    rw [hvar_eq, ← covariance_self ℓ.continuous.measurable.aemeasurable]
    have hcov := covarianceBilin_multivariateGaussian (μ := 0) hS qLp qLp
    have hcov_lhs :
        covarianceBilin (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)))
          qLp qLp =
            cov[ℓ, ℓ; multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))] :=
      covarianceBilin_apply_eq_cov
        (μ := multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)))
        IsGaussian.memLp_two_id qLp qLp
    rw [← hcov_lhs, hcov]
    have hqq : q ⬝ᵥ q = D⁻¹ := dotProduct_proj_self hA hD
    simp only [qLp, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hqq, div_eq_mul_inv]

end WantedExt.Biology.StatisticalGenetics
