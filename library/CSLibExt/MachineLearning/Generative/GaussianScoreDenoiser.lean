/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Generative.ScoreDiffusion
public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.Probability.Kernel.CondDistrib
import MathlibExt.MeasureTheory.Function.ConditionalExpectation.BestPredictor
import MathlibExt.Probability.Distributions.GaussianConditioning
import MathlibExt.Probability.Distributions.GaussianMLE
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Score and optimal denoiser for Gaussian data

Gaussian data `X₀ ~ N(μ, Σ)`, with `Σ` positive semidefinite and possibly singular, is observed in
independent Gaussian noise as `X = X₀ + σ ε`, with `ε ~ N(0, I)` and `σ > 0`. Write
`C = Σ + σ² I`, which is positive definite.

## Main results

* `score_and_optimal_denoiser`: `X ~ N(μ, C)`; the continuous Lebesgue density `p` of `X` is the
  Gaussian density with mean `μ` and covariance `C`, and its score
  (`Cslib.MachineLearning.ScoreDiffusion.logDensityScore`) is `∇ log p(x) = -C⁻¹ (x - μ)`. Given
  `X = x`, the data `X₀` is Gaussian with mean `μ + Σ C⁻¹ (x - μ)` and covariance
  `Σ - Σ C⁻¹ Σ = σ² Σ C⁻¹`, so the conditional expectation `E[X₀ | X]`, which has the least mean
  squared error among all measurable denoisers, is `μ + Σ C⁻¹ (X - μ)`; and
  `E[X₀ | X] = X + σ² ∇ log p(X)`.
* `score_and_optimal_denoiser_spectral`: the same score and denoiser in an orthonormal eigenbasis
  of `Σ`, zero eigenvalues included, and in the form with the matrix of the eigenvectors of
  positive eigenvalue.

The conditional law is Bayes' theorem for a linear-Gaussian observation
(`MetaMathlibExt.condDistrib_linear_add_of_indepFun`), the density is
`MetaMathlibExt.multivariateGaussian_eq_withDensity`, and the mean-squared optimality is
`MeasureTheory.integral_sq_sub_condExp_le`, applied to each coordinate.

## References

* [B. Wang and J. J. Vastola, *The Unreasonable Effectiveness of Gaussian Score Approximation for
  Diffusion Models and its Applications* (Sections 2.2 and 3.1)][wang2024gaussian]
-/

@[expose] public section

namespace Cslib.MachineLearning.GaussianScoreDenoiser

open MeasureTheory ProbabilityTheory Matrix WithLp MetaMathlibExt
open Cslib.MachineLearning.ScoreDiffusion (logDensityScore)
open scoped RealInnerProductSpace ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The log-density of a Gaussian with positive definite covariance `C` has gradient
`-C⁻¹ (x - μ)` at every `x`. -/
private theorem hasGradientAt_log_pdf (μ : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ}
    (hC : C.PosDef) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y => Real.log (multivariateGaussianPDFReal μ C y))
      (-toEuclideanLin C⁻¹ (x - μ)) x := by
  set A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := toEuclideanCLM (𝕜 := ℝ) C⁻¹
  have hAapp : ∀ v, A v = toEuclideanLin C⁻¹ v := fun v => rfl
  have hsymm : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫ := fun u v =>
    (isSymmetric_toEuclideanLin_iff.mpr hC.isHermitian.inv) u v
  set c : ℝ := -(Fintype.card ι / 2) * Real.log (2 * Real.pi) - Real.log C.det / 2
  have hlog : (fun y => Real.log (multivariateGaussianPDFReal μ C y)) =
      fun y => c - 2⁻¹ * ⟪y - μ, A (y - μ)⟫ := by
    funext y
    rw [log_multivariateGaussianPDFReal μ hC y, inner_toEuclideanCLM]
    ring
  rw [hlog, hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ ι => y - μ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x := (hasFDerivAt_id x).sub_const μ
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ ι => A (y - μ)) A x := by
    have := A.hasFDerivAt.comp x hf
    rwa [ContinuousLinearMap.comp_id] at this
  have hfin := ((hf.inner ℝ hg).const_mul 2⁻¹).const_sub c
  refine hfin.congr_fderiv ?_
  ext h
  simp only [neg_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_id', id_eq,
    fderivInnerCLM_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  rw [← hsymm, real_inner_comm (A (x - μ)) h, inner_neg_left, hAapp]
  ring

/-- The law of `σ ε` for `ε ~ N(0, I)` is `N(0, σ² I)`. -/
private theorem map_smul_eq_multivariateGaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ε : Ω → EuclideanSpace ℝ ι} (hε : Measurable ε)
    (hεl : P.map ε = multivariateGaussian 0 1) (σ : ℝ) :
    P.map (fun ω => σ • ε ω) = multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ)) := by
  have h1 : (fun ω => σ • ε ω) = toEuclideanLin (σ • (1 : Matrix ι ι ℝ)) ∘ ε := by
    funext ω
    simp
  rw [h1, ← Measure.map_map (continuous_toEuclideanLin _).measurable hε, hεl,
    map_toEuclideanLin_multivariateGaussian _ _ PosSemidef.one]
  congr 1
  · simp
  · simp [sq, smul_smul]

/-- `Σ (Σ + s I)⁻¹ = I - s (Σ + s I)⁻¹` when `Σ + s I` is invertible. -/
private theorem mul_inv_add_smul_one {S : Matrix ι ι ℝ} {s : ℝ}
    (h : IsUnit (S + s • (1 : Matrix ι ι ℝ)).det) :
    S * (S + s • 1)⁻¹ = 1 - s • (S + s • 1)⁻¹ := by
  set C := S + s • (1 : Matrix ι ι ℝ) with hC
  have hSeq : S = C - s • 1 := by rw [hC, add_sub_cancel_right]
  calc S * C⁻¹ = (C - s • 1) * C⁻¹ := by rw [← hSeq]
    _ = 1 - s • C⁻¹ := by
      rw [Matrix.sub_mul, mul_nonsing_inv _ h, Matrix.smul_mul, Matrix.one_mul]

/-- For a real square-integrable `f`, `∫⁻ ‖f‖ₑ² = ∫ f²`. -/
private theorem lintegral_eNorm_sq_eq_ofReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, f ω ^ 2 ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun ω => sq_nonneg _)]
  refine lintegral_congr fun ω => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The conditional expectation of a real square-integrable `Y` has the least mean squared error
among the `m`-measurable predictions, both sides in `[0, ∞]`. -/
private theorem lintegral_sub_condExp_sq_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {Y g : Ω → ℝ} (hY : MemLp Y 2 P)
    (hg : StronglyMeasurable[m] g) :
    ∫⁻ ω, ‖Y ω - P[Y | m] ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖Y ω - g ω‖ₑ ^ 2 ∂P := by
  by_cases hfin : ∫⁻ ω, ‖Y ω - g ω‖ₑ ^ 2 ∂P = ∞
  · rw [hfin]
    exact le_top
  have hYg : MemLp (fun ω => Y ω - g ω) 2 P := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (f := fun ω => Y ω - g ω)
      two_ne_zero ENNReal.ofNat_ne_top
      (hY.aestronglyMeasurable.sub (hg.mono hm).aestronglyMeasurable)]
    simpa using lt_top_iff_ne_top.mpr hfin
  have hgL : MemLp g 2 P := by
    have h := hY.sub hYg
    have heq : (Y - fun ω => Y ω - g ω) = g := by
      funext ω
      simp
    rwa [heq] at h
  rw [lintegral_eNorm_sq_eq_ofReal (f := fun ω => Y ω - P[Y | m] ω)
      (hY.sub (hY.condExp one_le_two)), lintegral_eNorm_sq_eq_ofReal hYg]
  exact ENNReal.ofReal_le_ofReal (integral_sq_sub_condExp_le hm hY hgL hg)

omit [DecidableEq ι] in
private theorem eNorm_sq_eq_sum (v : EuclideanSpace ℝ ι) : ‖v‖ₑ ^ 2 = ∑ i, ‖v i‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [DecidableEq ι] in
/-- A vector `M` whose coordinates are the conditional expectations of the coordinates of a
square-integrable `Y` has the least mean squared error among the `m`-measurable predictions. -/
private theorem lintegral_sub_sq_le_of_coord {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {Y M g : Ω → EuclideanSpace ℝ ι}
    (hY : MemLp Y 2 P) (hMm : AEStronglyMeasurable M P)
    (hM : ∀ i, (fun ω => M ω i) =ᵐ[P] P[fun ω => Y ω i | m]) (hg : StronglyMeasurable[m] g) :
    ∫⁻ ω, ‖Y ω - M ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖Y ω - g ω‖ₑ ^ 2 ∂P := by
  have hYM : ∀ i ∈ Finset.univ, AEMeasurable (fun ω => ‖(Y ω - M ω) i‖ₑ ^ 2) P := fun i _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
      (hY.aestronglyMeasurable.sub hMm)).eNorm.pow_const 2
  have hYg : ∀ i ∈ Finset.univ, AEMeasurable (fun ω => ‖(Y ω - g ω) i‖ₑ ^ 2) P := fun i _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
      (hY.aestronglyMeasurable.sub (hg.mono hm).aestronglyMeasurable)).eNorm.pow_const 2
  simp_rw [eNorm_sq_eq_sum]
  rw [lintegral_finsetSum' _ hYM, lintegral_finsetSum' _ hYg]
  refine Finset.sum_le_sum fun i _ => ?_
  have hYi : MemLp (fun ω => Y ω i) 2 P := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hY
  have hgi : StronglyMeasurable[m] fun ω => g ω i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_stronglyMeasurable hg
  calc ∫⁻ ω, ‖(Y ω - M ω) i‖ₑ ^ 2 ∂P
      = ∫⁻ ω, ‖Y ω i - P[fun ω => Y ω i | m] ω‖ₑ ^ 2 ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hM i] with ω hω
        rw [PiLp.sub_apply, hω]
    _ ≤ ∫⁻ ω, ‖Y ω i - g ω i‖ₑ ^ 2 ∂P := lintegral_sub_condExp_sq_le hm hYi hgi
    _ = ∫⁻ ω, ‖(Y ω - g ω) i‖ₑ ^ 2 ∂P := by simp_rw [PiLp.sub_apply]

/-- The mean of a coordinate of a multivariate Gaussian is that coordinate of its mean. -/
private theorem integral_apply_multivariateGaussian (a : EuclideanSpace ℝ ι)
    (T : Matrix ι ι ℝ) (i : ι) : ∫ y, y i ∂multivariateGaussian a T = a i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian a T))
  simpa using h

/-- **Score and optimal denoiser for Gaussian data.** Let $\iota$ be a finite index set (for
instance $\{1, \dots, D\}$ with $D \ge 1$; $\iota$ may also be empty) and $\mathbb{R}^\iota$ the
Euclidean space. Let $\mu \in \mathbb{R}^\iota$ and let $\Sigma$ (`S`) be a real positive
semidefinite $\iota \times \iota$ matrix, possibly singular (symmetry is part of Mathlib's
`PosSemidef`). On a probability space $(\Omega, P)$ let $X_0$ and $\varepsilon$ be independent
measurable random vectors in $\mathbb{R}^\iota$ with laws $\mathcal{N}(\mu, \Sigma)$ and
$\mathcal{N}(0, I)$ (`multivariateGaussian`). Let $\sigma > 0$, $X = X_0 + \sigma \varepsilon$ and
$C = \Sigma + \sigma^2 I$. Let $p$ be the Gaussian density with mean $\mu$ and covariance $C$
(`MetaMathlibExt.multivariateGaussianPDFReal μ C`),

$$p(x) = (2\pi)^{-|\iota|/2} (\det C)^{-1/2} \exp\left(-\tfrac{1}{2} (x - \mu)^{\top} C^{-1}
(x - \mu)\right),$$

let $m(x) = \mu + \Sigma C^{-1} (x - \mu)$, let $\hat{X}_0$ (`condMean`) be the conditional
expectation, with respect to $P$, of $X_0$ given the σ-algebra generated by $X$, and write
$\nabla \log p$ for the score `logDensityScore p`, Mathlib's gradient of $\log p$. A real function
$q$ is read as a density through `ENNReal.ofReal`, which sends negative values to $0$. Then:

* $C$ is positive definite, hence invertible.
* (a) $X \sim \mathcal{N}(\mu, C)$.
* (b) $p$ is continuous and is a density of the law of $X$ with respect to Lebesgue measure, and
  every continuous $q : \mathbb{R}^\iota \to \mathbb{R}$ that is a density of the law of $X$
  equals $p$. For every $x$, $\log p$ is differentiable at $x$ with gradient
  $-C^{-1} (x - \mu)$; so $\nabla \log p(x) = -C^{-1} (x - \mu)$ for every $x$.
* (c) For almost every $x$ with respect to the law of $X$, the conditional distribution of $X_0$
  given $X = x$ (`condDistrib`) is $\mathcal{N}(m(x), \Sigma - \Sigma C^{-1} \Sigma)$; the matrix
  $\Sigma - \Sigma C^{-1} \Sigma$ is positive semidefinite and equals $\sigma^2 \Sigma C^{-1}$.
  The density $p$ is positive everywhere and the law of $X$ has the same null sets as Lebesgue
  measure. For almost every $x$ (law of $X$) the mean of the conditional distribution of $X_0$
  given $X = x$ is $m(x)$, and $\hat{X}_0 = m(X)$ almost surely. $\hat{X}_0$ is the optimal
  denoiser in the mean-squared sense: $\mathbb{E} \|X_0 - \hat{X}_0\|^2 \le
  \mathbb{E} \|X_0 - f(X)\|^2$ for every measurable $f : \mathbb{R}^\iota \to \mathbb{R}^\iota$,
  both sides as integrals in $[0, \infty]$. Moreover $X_0$ is integrable and, almost surely,
  $\hat{X}_0$ is the mean of the conditional distribution of $X_0$ given $X$, taken at $X$.
* (d) For every $x$, $x + \sigma^2 \bigl(-C^{-1} (x - \mu)\bigr) = m(x)$. Hence for almost every
  $x$ (law of $X$) the mean of the conditional distribution of $X_0$ given $X = x$ is
  $x + \sigma^2 \nabla \log p(x)$, and $\hat{X}_0 = X + \sigma^2 \nabla \log p(X)$ almost surely.

Source: [B. Wang and J. J. Vastola, *The Unreasonable Effectiveness of Gaussian Score
Approximation for Diffusion Models and its Applications* (Section 2.2, equations (5) and
(6))][wang2024gaussian]. The source states that at noise scale $\sigma$ the score is that of
$\mathcal{N}(\mu, \Sigma + \sigma^2 I)$, equation (5), and gives the optimal denoiser, equation (6).
The conditional distribution in (c), the uniqueness of the continuous density, the identity in
(d) and the measure-theoretic form of the statements are derived here. -/
theorem score_and_optimal_denoiser {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {X₀ ε : Ω → EuclideanSpace ℝ ι} (hX₀ : Measurable X₀) (hε : Measurable ε)
    (hind : IndepFun X₀ ε P) (hX₀l : P.map X₀ = multivariateGaussian μ S)
    (hεl : P.map ε = multivariateGaussian 0 1) {σ : ℝ} (hσ : 0 < σ) :
    let X : Ω → EuclideanSpace ℝ ι := fun ω => X₀ ω + σ • ε ω
    let C : Matrix ι ι ℝ := S + σ ^ 2 • 1
    let p : EuclideanSpace ℝ ι → ℝ := multivariateGaussianPDFReal μ C
    let m : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun x => μ + toEuclideanLin (S * C⁻¹) (x - μ)
    let condMean : Ω → EuclideanSpace ℝ ι := P[X₀ | MeasurableSpace.comap X inferInstance]
    (C.PosDef ∧ IsUnit C) ∧
    P.map X = multivariateGaussian μ C ∧
    (Continuous p ∧ P.map X = volume.withDensity (fun x => ENNReal.ofReal (p x)) ∧
      (∀ q : EuclideanSpace ℝ ι → ℝ, Continuous q →
        P.map X = volume.withDensity (fun x => ENNReal.ofReal (q x)) → q = p) ∧
      (∀ x, HasGradientAt (fun y => Real.log (p y)) (-toEuclideanLin C⁻¹ (x - μ)) x) ∧
      logDensityScore p = fun x => -toEuclideanLin C⁻¹ (x - μ)) ∧
    ((∀ᵐ x ∂P.map X, condDistrib X₀ X P x = multivariateGaussian (m x) (S - S * C⁻¹ * S)) ∧
      (S - S * C⁻¹ * S).PosSemidef ∧ S - S * C⁻¹ * S = σ ^ 2 • (S * C⁻¹) ∧
      (∀ x, 0 < p x) ∧ ae (P.map X) = ae volume ∧
      (∀ᵐ x ∂P.map X, ∫ y, y ∂condDistrib X₀ X P x = m x) ∧
      condMean =ᵐ[P] (fun ω => m (X ω)) ∧
      (∀ f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, Measurable f →
        ∫⁻ ω, ‖X₀ ω - condMean ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖X₀ ω - f (X ω)‖ₑ ^ 2 ∂P) ∧
      Integrable X₀ P ∧
      condMean =ᵐ[P] (fun ω => ∫ y, y ∂condDistrib X₀ X P (X ω))) ∧
    ((∀ x, x + σ ^ 2 • -toEuclideanLin C⁻¹ (x - μ) = m x) ∧
      (∀ᵐ x ∂P.map X, ∫ y, y ∂condDistrib X₀ X P x = x + σ ^ 2 • logDensityScore p x) ∧
      condMean =ᵐ[P] (fun ω => X ω + σ ^ 2 • logDensityScore p (X ω))) := by
  intro X C p m condMean
  have hσ2 : (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul (pow_pos hσ 2)
  have hC : C.PosDef := PosDef.posSemidef_add hS hσ2
  have hCdet : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC.isUnit
  have hσε : Measurable fun ω => σ • ε ω := hε.const_smul σ
  have hσεl := map_smul_eq_multivariateGaussian hε hεl σ
  have hind' : IndepFun X₀ (fun ω => σ • ε ω) P :=
    hind.comp measurable_id (measurable_const_smul σ)
  have hXm : Measurable X := hX₀.add hσε
  have hXeq : (fun ω => toEuclideanLin (1 : Matrix ι ι ℝ) (X₀ ω) + σ • ε ω) = X := by
    funext ω
    rw [toEuclideanLin_one_apply]
  -- (a) the law of `X`
  have ha : P.map X = multivariateGaussian μ C := by
    have h := map_linear_add_of_indepFun hX₀ hσε hind' hS hσ2.posSemidef hX₀l hσεl
      (1 : Matrix ι ι ℝ)
    rw [hXeq] at h
    simp only [transpose_one, Matrix.mul_one, Matrix.one_mul, toEuclideanLin_one_apply,
      add_zero] at h
    exact h
  -- (b) the density and the score
  have hdens : P.map X = volume.withDensity (fun x => ENNReal.ofReal (p x)) := by
    rw [ha]
    exact multivariateGaussian_eq_withDensity μ hC
  have hpos : ∀ x, 0 < p x := multivariateGaussianPDFReal_pos μ hC
  have hpcont : Continuous p := by
    change Continuous fun x => multivariateGaussianPDFReal μ C x
    unfold multivariateGaussianPDFReal
    fun_prop
  have hpm : Measurable fun x => ENNReal.ofReal (p x) := hpcont.measurable.ennreal_ofReal
  have huniq : ∀ q : EuclideanSpace ℝ ι → ℝ, Continuous q →
      P.map X = volume.withDensity (fun x => ENNReal.ofReal (q x)) → q = p := by
    intro q hq hqX
    have h1 := hdens.symm.trans hqX
    rw [withDensity_eq_iff_of_sigmaFinite hpm.aemeasurable
      hq.measurable.ennreal_ofReal.aemeasurable] at h1
    have h2 := (Continuous.ae_eq_iff_eq volume (ENNReal.continuous_ofReal.comp hpcont)
      (ENNReal.continuous_ofReal.comp hq)).mp h1
    funext x
    have h3 : ENNReal.ofReal (p x) = ENNReal.ofReal (q x) := congrFun h2 x
    have hqx : 0 < q x := ENNReal.ofReal_pos.mp (h3 ▸ ENNReal.ofReal_pos.mpr (hpos x))
    exact ((ENNReal.ofReal_eq_ofReal_iff (hpos x).le hqx.le).mp h3).symm
  have hgrad : ∀ x, HasGradientAt (fun y => Real.log (p y)) (-toEuclideanLin C⁻¹ (x - μ)) x :=
    hasGradientAt_log_pdf μ hC
  have hscore : logDensityScore p = fun x => -toEuclideanLin C⁻¹ (x - μ) := gradient_eq hgrad
  -- (c) the conditional law of `X₀` given `X`, and the conditional expectation
  have hcd : ∀ᵐ x ∂P.map X,
      condDistrib X₀ X P x = multivariateGaussian (m x) (S - S * C⁻¹ * S) := by
    have h := condDistrib_linear_add_of_indepFun hX₀ hσε hind' hS hσ2.posSemidef hX₀l hσεl
      (1 : Matrix ι ι ℝ) (by simpa using hCdet)
    rw [hXeq] at h
    simp only [transpose_one, Matrix.mul_one, Matrix.one_mul, toEuclideanLin_one_apply] at h
    exact h
  have hpost : (S - S * C⁻¹ * S).PosSemidef := by
    have h := posSemidef_sub_mul_inv_mul hS hσ2 (1 : Matrix ι ι ℝ)
    simp only [transpose_one, Matrix.mul_one, Matrix.one_mul] at h
    exact h
  have hcov : S - S * C⁻¹ * S = σ ^ 2 • (S * C⁻¹) := by
    have hCS : C - S = σ ^ 2 • 1 := by simp [C]
    calc S - S * C⁻¹ * S = S * C⁻¹ * (C - S) := by
          rw [Matrix.mul_sub, Matrix.mul_assoc S C⁻¹ C, nonsing_inv_mul _ hCdet, Matrix.mul_one]
      _ = σ ^ 2 • (S * C⁻¹) := by rw [hCS, Matrix.mul_smul, Matrix.mul_one]
  have hae : ae (P.map X) = ae volume := by
    rw [hdens]
    refine le_antisymm (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact (withDensity_absolutelyContinuous' hpm.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hpos x)).ne')).ae_le
  have hmean : ∀ᵐ x ∂P.map X, ∫ y, y ∂condDistrib X₀ X P x = m x := by
    filter_upwards [hcd] with x hx
    rw [hx, integral_id_multivariateGaussian]
  have hX₀L2 : MemLp X₀ 2 P := by
    have h := IsGaussian.memLp_id (multivariateGaussian μ S) 2 (by norm_num)
    rw [← hX₀l] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id hX₀.aemeasurable).mp h
  have hX₀int : Integrable X₀ P := hX₀L2.integrable one_le_two
  have hce : condMean =ᵐ[P] fun ω => ∫ y, y ∂condDistrib X₀ X P (X ω) :=
    condExp_ae_eq_integral_condDistrib' hXm hX₀int
  have hcem : condMean =ᵐ[P] fun ω => m (X ω) := by
    filter_upwards [hce, ae_of_ae_map hXm.aemeasurable hmean] with ω h1 h2
    rw [h1, h2]
  -- the conditional expectation is the optimal denoiser in the mean-squared sense
  have hmmse : ∀ f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, Measurable f →
      ∫⁻ ω, ‖X₀ ω - condMean ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖X₀ ω - f (X ω)‖ₑ ^ 2 ∂P := by
    intro f hf
    have hcoord : ∀ i, (fun ω => m (X ω) i) =ᵐ[P]
        P[fun ω => X₀ ω i | MeasurableSpace.comap X inferInstance] := by
      intro i
      have h := condExp_ae_eq_integral_condDistrib (μ := P) hXm hX₀.aemeasurable
        (f := fun z : EuclideanSpace ℝ ι => z i)
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.stronglyMeasurable
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hX₀int)
      filter_upwards [h, ae_of_ae_map hXm.aemeasurable hcd] with ω h1 h2
      rw [h1, h2, integral_apply_multivariateGaussian]
    have hmc : Continuous m := by fun_prop
    calc ∫⁻ ω, ‖X₀ ω - condMean ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖X₀ ω - m (X ω)‖ₑ ^ 2 ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hcem] with ω hω
          rw [hω]
      _ ≤ ∫⁻ ω, ‖X₀ ω - f (X ω)‖ₑ ^ 2 ∂P :=
          lintegral_sub_sq_le_of_coord hXm.comap_le hX₀L2
            (hmc.measurable.comp hXm).aestronglyMeasurable hcoord
            (hf.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  -- (d) the denoiser in terms of the score
  have hSC : S * C⁻¹ = 1 - σ ^ 2 • C⁻¹ := mul_inv_add_smul_one hCdet
  have hid : ∀ x, x + σ ^ 2 • -toEuclideanLin C⁻¹ (x - μ) = m x := by
    intro x
    change x + σ ^ 2 • -toEuclideanLin C⁻¹ (x - μ) = μ + toEuclideanLin (S * C⁻¹) (x - μ)
    rw [hSC]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply, smul_neg, smul_sub]
    abel
  have hmean' : ∀ᵐ x ∂P.map X,
      ∫ y, y ∂condDistrib X₀ X P x = x + σ ^ 2 • logDensityScore p x := by
    filter_upwards [hmean] with x hx
    rw [hx, hscore, hid]
  have htweedie : condMean =ᵐ[P] fun ω => X ω + σ ^ 2 • logDensityScore p (X ω) := by
    filter_upwards [hcem] with ω hω
    rw [hω, hscore, hid]
  exact ⟨⟨hC, hC.isUnit⟩, ha, ⟨hpcont, hdens, huniq, hgrad, hscore⟩,
    ⟨hcd, hpost, hcov, hpos, hae, hmean, hcem, hmmse, hX₀int, hce⟩, ⟨hid, hmean', htweedie⟩⟩

/-- `(∑ₖ cₖ uₖ uₖᵀ) v = ∑ₖ cₖ ⟨uₖ, v⟩ uₖ`. -/
private theorem toEuclideanLin_sum_smul_vecMulVec {κ : Type*} (s : Finset κ) (c : κ → ℝ)
    (u : κ → EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ ι) :
    toEuclideanLin (∑ k ∈ s, c k • vecMulVec (ofLp (u k)) (ofLp (u k))) v =
      ∑ k ∈ s, (c k * ⟪u k, v⟫) • u k := by
  apply WithLp.ofLp_injective
  simp only [ofLp_toLpLin, toLin'_apply, sum_mulVec, smul_mulVec, vecMulVec_mulVec,
    WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    op_smul_eq_smul, smul_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_comm]

/-- An orthonormal basis `u` of `ℝ^ι` resolves the identity: `∑ₖ uₖ uₖᵀ = I`. -/
private theorem sum_vecMulVec_eq_one (u : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) :
    ∑ k, vecMulVec (ofLp (u k)) (ofLp (u k)) = 1 := by
  apply toEuclideanLin.injective
  refine LinearMap.ext fun v => ?_
  have h := toEuclideanLin_sum_smul_vecMulVec Finset.univ (fun _ => (1 : ℝ)) (fun k => u k) v
  simp only [one_smul, one_mul] at h
  rw [h, toEuclideanLin_one_apply]
  exact u.sum_repr' v

/-- **Spectral form of the score and optimal denoiser for Gaussian data.** Let $\iota$ be a
finite index set, $\mu \in \mathbb{R}^\iota$ and $\Sigma$ (`S`) a real positive semidefinite
$\iota \times \iota$ matrix, possibly singular. On a probability space $(\Omega, P)$ let $X_0$ and
$\varepsilon$ be independent measurable random vectors in $\mathbb{R}^\iota$ with laws
$\mathcal{N}(\mu, \Sigma)$ and $\mathcal{N}(0, I)$, let $\sigma > 0$, $X = X_0 + \sigma \varepsilon$
and $C = \Sigma + \sigma^2 I$, let $p$ be the Gaussian density with mean $\mu$ and covariance $C$
(`MetaMathlibExt.multivariateGaussianPDFReal μ C`), and let $\hat{X}_0$ (`condMean`) be the
conditional expectation, with respect to $P$, of $X_0$ given the σ-algebra generated by $X$. Let
$(u_k)_{k \in \iota}$ (`u`) be an orthonormal basis of $\mathbb{R}^\iota$ of eigenvectors of
$\Sigma$, with $\Sigma u_k = \lambda_k u_k$ (`ev k` is $\lambda_k$), zero eigenvalues included,
and write $u_k u_k^{\top}$ for the outer product (`vecMulVec`). Let
$K = \{k \mid \lambda_k > 0\}$, let $U$ be the $\iota \times K$ matrix with columns $u_k$,
$k \in K$, and let $\tilde{\Lambda}_\sigma$ be the diagonal $K \times K$ matrix with entries
$\lambda_k / (\lambda_k + \sigma^2)$. Then:

* $\lambda_k \ge 0$ for every $k$.
* $C^{-1} = \sum_{k} (\lambda_k + \sigma^2)^{-1} u_k u_k^{\top}$ and
  $\Sigma C^{-1} = \sum_{k} \frac{\lambda_k}{\lambda_k + \sigma^2} u_k u_k^{\top}$.
* For every $x$, $\log p$ is differentiable at $x$ with gradient
  $-\sum_{k} \frac{\langle u_k, x - \mu \rangle}{\lambda_k + \sigma^2} u_k$.
* For almost every $x$ with respect to the law of $X$, the mean of the conditional distribution of
  $X_0$ given $X = x$ is
  $\mu + \sum_{k} \frac{\lambda_k}{\lambda_k + \sigma^2} \langle u_k, x - \mu \rangle u_k$, and
  almost surely $\hat{X}_0$ is this expression at $x = X$.
* If $\lambda_k = 0$, then for every $x$ the $k$-th term
  $-\frac{\langle u_k, x - \mu \rangle}{\lambda_k + \sigma^2} u_k$ of the gradient is
  $-\sigma^{-2} \langle u_k, x - \mu \rangle u_k$, and the $k$-th term
  $\frac{\lambda_k}{\lambda_k + \sigma^2} \langle u_k, x - \mu \rangle u_k$ of the conditional mean
  is $0$.
* $\sum_{\lambda_k = 0} u_k u_k^{\top} = I - U U^{\top}$. For every $x$, $\log p$ is differentiable
  at $x$ with gradient $-\sigma^{-2} (I - U \tilde{\Lambda}_\sigma U^{\top}) (x - \mu)$. For almost
  every $x$ (law of $X$) the mean of the conditional distribution of $X_0$ given $X = x$ is
  $\mu + U \tilde{\Lambda}_\sigma U^{\top} (x - \mu)$, and almost surely
  $\hat{X}_0 = \mu + U \tilde{\Lambda}_\sigma U^{\top} (X - \mu)$.

Source: [B. Wang and J. J. Vastola, *The Unreasonable Effectiveness of Gaussian Score
Approximation for Diffusion Models and its Applications* (Section 3.1, equations (12) and
(13))][wang2024gaussian]. The source gives the score and the optimal denoiser in terms of $U$ and
$\tilde{\Lambda}_\sigma$; the sums over a full eigenbasis, the terms of zero eigenvalue, the
identity $\sum_{\lambda_k = 0} u_k u_k^{\top} = I - U U^{\top}$ and the measure-theoretic form of
the statements are derived here. -/
theorem score_and_optimal_denoiser_spectral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {X₀ ε : Ω → EuclideanSpace ℝ ι} (hX₀ : Measurable X₀)
    (hε : Measurable ε) (hind : IndepFun X₀ ε P) (hX₀l : P.map X₀ = multivariateGaussian μ S)
    (hεl : P.map ε = multivariateGaussian 0 1) {σ : ℝ} (hσ : 0 < σ)
    (u : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (ev : ι → ℝ)
    (hu : ∀ k, toEuclideanLin S (u k) = ev k • u k) :
    let X : Ω → EuclideanSpace ℝ ι := fun ω => X₀ ω + σ • ε ω
    let C : Matrix ι ι ℝ := S + σ ^ 2 • 1
    let p : EuclideanSpace ℝ ι → ℝ := multivariateGaussianPDFReal μ C
    let condMean : Ω → EuclideanSpace ℝ ι := P[X₀ | MeasurableSpace.comap X inferInstance]
    let uuT : ι → Matrix ι ι ℝ := fun k => vecMulVec (ofLp (u k)) (ofLp (u k))
    let U : Matrix ι {k // 0 < ev k} ℝ := Matrix.of fun i k => u k i
    let Λ : Matrix {k // 0 < ev k} {k // 0 < ev k} ℝ := diagonal fun k => ev k / (ev k + σ ^ 2)
    (∀ k, 0 ≤ ev k) ∧
    C⁻¹ = ∑ k, (ev k + σ ^ 2)⁻¹ • uuT k ∧
    S * C⁻¹ = ∑ k, (ev k / (ev k + σ ^ 2)) • uuT k ∧
    (∀ x, HasGradientAt (fun y => Real.log (p y))
      (-∑ k, (⟪u k, x - μ⟫ / (ev k + σ ^ 2)) • u k) x) ∧
    (∀ᵐ x ∂P.map X, ∫ y, y ∂condDistrib X₀ X P x =
      μ + ∑ k, (ev k / (ev k + σ ^ 2) * ⟪u k, x - μ⟫) • u k) ∧
    condMean =ᵐ[P] (fun ω => μ + ∑ k, (ev k / (ev k + σ ^ 2) * ⟪u k, X ω - μ⟫) • u k) ∧
    (∀ k, ev k = 0 → ∀ x : EuclideanSpace ℝ ι,
      -((⟪u k, x - μ⟫ / (ev k + σ ^ 2)) • u k) = -(((σ ^ 2)⁻¹ * ⟪u k, x - μ⟫) • u k) ∧
      (ev k / (ev k + σ ^ 2) * ⟪u k, x - μ⟫) • u k = 0) ∧
    ∑ k with ev k = 0, uuT k = 1 - U * Uᵀ ∧
    (∀ x, HasGradientAt (fun y => Real.log (p y))
      (-((σ ^ 2)⁻¹ • toEuclideanLin (1 - U * Λ * Uᵀ) (x - μ))) x) ∧
    (∀ᵐ x ∂P.map X, ∫ y, y ∂condDistrib X₀ X P x = μ + toEuclideanLin (U * Λ * Uᵀ) (x - μ)) ∧
    condMean =ᵐ[P] (fun ω => μ + toEuclideanLin (U * Λ * Uᵀ) (X ω - μ)) := by
  intro X C p condMean uuT U Λ
  obtain ⟨⟨hC, -⟩, -, ⟨-, -, -, hgrad, -⟩, ⟨-, -, -, -, -, hmean, hcem, -, -, -⟩, -⟩ :=
    score_and_optimal_denoiser hS hX₀ hε hind hX₀l hεl hσ
  have hgrad' : ∀ x, HasGradientAt (fun y => Real.log (p y)) (-toEuclideanLin C⁻¹ (x - μ)) x :=
    hgrad
  have hmean' : ∀ᵐ x ∂P.map X,
      ∫ y, y ∂condDistrib X₀ X P x = μ + toEuclideanLin (S * C⁻¹) (x - μ) := hmean
  have hcem' : condMean =ᵐ[P] fun ω => μ + toEuclideanLin (S * C⁻¹) (X ω - μ) := hcem
  have hCdet : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC.isUnit
  have hσ2 : 0 < σ ^ 2 := pow_pos hσ 2
  -- the eigenvalues are nonnegative
  have hev : ∀ k, 0 ≤ ev k := by
    intro k
    have h1 : ⟪u k, toEuclideanLin S (u k)⟫ = ev k := by
      rw [hu k, inner_smul_right, real_inner_self_eq_norm_sq, u.orthonormal.1 k]
      ring
    have h2 : 0 ≤ ⟪u k, toEuclideanLin S (u k)⟫ := by
      have := hS.dotProduct_mulVec_nonneg (ofLp (u k))
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using this
    linarith
  have hden : ∀ k, ev k + σ ^ 2 ≠ 0 := fun k => (add_pos_of_nonneg_of_pos (hev k) hσ2).ne'
  have hSu : ∀ k, S *ᵥ ofLp (u k) = ev k • ofLp (u k) := fun k => by
    have := congrArg ofLp (hu k)
    simpa using this
  -- the spectral forms of `C⁻¹` and `Σ C⁻¹`
  have hCinv : C⁻¹ = ∑ k, (ev k + σ ^ 2)⁻¹ • vecMulVec (ofLp (u k)) (ofLp (u k)) := by
    refine inv_eq_right_inv ?_
    rw [Matrix.mul_sum]
    calc ∑ k, C * ((ev k + σ ^ 2)⁻¹ • vecMulVec (ofLp (u k)) (ofLp (u k)))
        = ∑ k, vecMulVec (ofLp (u k)) (ofLp (u k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_smul, mul_vecMulVec]
          simp only [C, add_mulVec, smul_mulVec, one_mulVec, hSu, ← add_smul, smul_vecMulVec,
            smul_smul, inv_mul_cancel₀ (hden k), one_smul]
      _ = 1 := sum_vecMulVec_eq_one u
  have hSCinv :
      S * C⁻¹ = ∑ k, (ev k / (ev k + σ ^ 2)) • vecMulVec (ofLp (u k)) (ofLp (u k)) := by
    rw [hCinv, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, mul_vecMulVec, hSu, smul_vecMulVec, smul_smul, div_eq_inv_mul]
  have hCinv_app : ∀ v, toEuclideanLin C⁻¹ v = ∑ k, (⟪u k, v⟫ / (ev k + σ ^ 2)) • u k := by
    intro v
    rw [hCinv, toEuclideanLin_sum_smul_vecMulVec]
    simp_rw [div_eq_inv_mul]
  have hSC_app : ∀ v, toEuclideanLin (S * C⁻¹) v =
      ∑ k, (ev k / (ev k + σ ^ 2) * ⟪u k, v⟫) • u k := by
    intro v
    rw [hSCinv, toEuclideanLin_sum_smul_vecMulVec]
  -- the form with the eigenvectors of positive eigenvalue
  have hpos_iff : ∀ k, ¬ev k = 0 ↔ 0 < ev k := fun k =>
    ⟨fun h => lt_of_le_of_ne (hev k) (Ne.symm h), fun h => h.ne'⟩
  have hsub : ∀ f : ι → Matrix ι ι ℝ,
      ∑ k : {k // 0 < ev k}, f k = ∑ k with 0 < ev k, f k := fun f =>
    (Finset.sum_subtype _ (fun k => by simp) f).symm
  have hUU : U * Uᵀ = ∑ k with 0 < ev k, vecMulVec (ofLp (u k)) (ofLp (u k)) := by
    rw [← hsub]
    ext i j
    simp [U, Matrix.mul_apply, vecMulVec_apply, Matrix.sum_apply]
  have hULU : U * Λ * Uᵀ = S * C⁻¹ := by
    rw [hSCinv, ← Finset.sum_filter_of_ne (p := fun k => 0 < ev k) ?_, ← hsub]
    · ext i j
      rw [Matrix.mul_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [U, Λ, Matrix.mul_diagonal, transpose_apply, of_apply, Matrix.smul_apply,
        vecMulVec_apply, smul_eq_mul]
      ring
    · intro k _ hk
      by_contra hneg
      have hk0 : ev k = 0 := le_antisymm (not_lt.mp hneg) (hev k)
      exact hk (by rw [hk0, zero_div, zero_smul])
  have hM6 : ∑ k with ev k = 0, vecMulVec (ofLp (u k)) (ofLp (u k)) = 1 - U * Uᵀ := by
    rw [hUU, ← sum_vecMulVec_eq_one u,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => ev k = 0),
      Finset.filter_congr (fun k _ => hpos_iff k), add_sub_cancel_right]
  have hU_app : ∀ v, (σ ^ 2)⁻¹ • toEuclideanLin (1 - U * Λ * Uᵀ) v = toEuclideanLin C⁻¹ v := by
    intro v
    rw [hULU, mul_inv_add_smul_one hCdet, sub_sub_cancel, map_smul, LinearMap.smul_apply,
      inv_smul_smul₀ hσ2.ne']
  refine ⟨hev, hCinv, hSCinv, fun x => ?_, ?_, ?_, ?_, hM6, fun x => ?_, ?_, ?_⟩
  · have h := hgrad' x
    rwa [hCinv_app] at h
  · filter_upwards [hmean'] with x hx
    rw [hx, hSC_app]
  · filter_upwards [hcem'] with ω hω
    rw [hω, hSC_app]
  · intro k hk x
    rw [hk]
    exact ⟨by rw [zero_add, div_eq_inv_mul], by rw [zero_div, zero_mul, zero_smul]⟩
  · have h := hgrad' x
    rwa [← hU_app (x - μ)] at h
  · filter_upwards [hmean'] with x hx
    rw [hx, hULU]
  · filter_upwards [hcem'] with ω hω
    rw [hω, hULU]

end Cslib.MachineLearning.GaussianScoreDenoiser
