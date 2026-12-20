/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianMLE
public import MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge
public import MathlibExt.Probability.Statistics.MetaAnalysis

/-!
# Fixed-effects meta-analysis of correlated effect estimates

For a nonempty finite list of real estimates with common mean $\beta$ and known positive definite
covariance $\Sigma$, the fixed-effects summary gives the pooled estimate and its variance. It is
one-column generalized least squares, so it is best among linear estimators unbiased for every
common mean. For a joint Gaussian law it uniquely maximizes the likelihood over $\beta$, and the
estimate divided by its standard error is standard normal under $\beta = 0$. Diagonal covariance
recovers inverse-variance weighting. The same arithmetic can be used with positive working
variances exactly when all precision row sums are positive; this is not an independence result.

## References

* Jae Hoon Sul, Buhm Han, Chun Ye, Ted Choi and Eleazar Eskin,
  *Effectively Identifying eQTLs from Multiple Tissues by Combining Mixed Model and Meta-analytic
  Approaches*, PLOS Genetics 9(6) (2013), e1003491, Materials and Methods, Equations (3)–(5) and
  (7), and the unnumbered formulas in “Accounting for covariance of effect size estimates”.
  https://doi.org/10.1371/journal.pgen.1003491
* Buhm Han, Dat Duong, Jae Hoon Sul, Paul I W de Bakker, Eleazar Eskin and Soumya Raychaudhuri,
  *A general framework for meta-analyzing dependent studies with overlapping subjects in
  association mapping*, Human Molecular Genetics 25(9) (2016), 1857–1866, “Collapsing”.
* Dan-Yu Lin and Patrick F Sullivan, *Meta-Analysis of Genome-wide Association Studies with
  Overlapping Subjects*, American Journal of Human Genetics 85(6) (2009), 862–872, “Methods”.
* A. C. Aitken, *On least squares and linear combination of observations*, Proceedings of the
  Royal Society of Edinburgh 55 (1936), 42–48. The GLS arguments use `aitken` and
  `covariance_glsEstimator` from the ATLAS generalized least squares modules.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory WithLp
open scoped NNReal RealInnerProductSpace
open MathlibExt.Probability.Statistics.GeneralizedLeastSquares
  MathlibExt.Probability.Statistics.GeneralizedLeastSquaresBridge

namespace MathlibExt.Probability.Statistics.MetaAnalysis

variable {k : ℕ} [NeZero k] {V : Matrix (Fin k) (Fin k) ℝ}

/-- **Fixed-effects meta-analysis of correlated estimates.** For $k>0$ estimates $y$ and a
positive definite covariance matrix $\Sigma$, return the one-column GLS estimate with all-ones
design and the reciprocal total precision. The pair equals
$(\mathbf 1^\top\Sigma^{-1}y/d, d^{-1})$, where $d=\mathbf 1^\top\Sigma^{-1}\mathbf 1$.
`correlatedFixedEffectSummary_eq_rowSums` gives the formula and proves $d>0$;
`correlatedFixedEffectSummary_moments` identifies $d^{-1}$ as the estimator variance when the
coordinates are square-integrable with common mean and covariance $\Sigma$.
See Sul et al. (2013), Materials and Methods, “Accounting for covariance of effect size
estimates”, the unnumbered formulas following Equation (7). -/
noncomputable def correlatedFixedEffectSummary {k : ℕ} [NeZero k]
    (V : Matrix (Fin k) (Fin k) ℝ) (_hV : V.PosDef) (y : Fin k → ℝ) : ℝ × ℝ :=
  let X : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun _ _ => 1
  let d := (1 : Fin k → ℝ) ⬝ᵥ V⁻¹ *ᵥ 1
  (glsEstimator X V y 0, d⁻¹)

local notation "ones" => (1 : Fin k → ℝ)
local notation "precision(" S ")" => ((S)⁻¹ *ᵥ (1 : Fin k → ℝ))
local notation "total(" S ")" => ((1 : Fin k → ℝ) ⬝ᵥ precision(S))

private lemma total_pos (hV : V.PosDef) : 0 < total(V) :=
  hV.inv.dotProduct_mulVec_pos (by
    intro h
    have hi := congrFun h (⟨0, NeZero.pos k⟩ : Fin k)
    norm_num at hi)

omit [NeZero k] in
private lemma vecMul_precision (hV : V.PosDef) : ones ᵥ* V⁻¹ = precision(V) := by
  have ht : (V⁻¹)ᵀ = V⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV.inv.isHermitian.eq
  rw [← vecMul_transpose, ht]

omit [NeZero k] in
private lemma precision_dot (hV : V.PosDef) (y : Fin k → ℝ) :
    ones ⬝ᵥ V⁻¹ *ᵥ y = precision(V) ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_precision hV]

private abbrev intercept (k : ℕ) : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun _ _ => 1

omit [NeZero k] in
private lemma intercept_mulVec (b : Fin 1 → ℝ) :
    intercept k *ᵥ b = fun _ => b 0 := by
  funext i
  simp [mulVec, dotProduct]

private lemma intercept_fullRank : LinearIndependent ℝ (intercept k).col := by
  apply Matrix.mulVec_injective_iff.mp
  intro b c h
  rw [intercept_mulVec, intercept_mulVec] at h
  exact funext fun j => Subsingleton.elim j (0 : Fin 1) ▸
    congrFun h (⟨0, NeZero.pos k⟩ : Fin k)

omit [NeZero k] in
private lemma intercept_gram (hV : V.PosDef) :
    (intercept k)ᵀ * V⁻¹ * intercept k = Matrix.diagonal (fun _ : Fin 1 => total(V)) := by
  ext i j
  have hij : i = j := Subsingleton.elim _ _
  subst j
  rw [Matrix.diagonal_apply_eq]
  change (ones ᵥ* V⁻¹) ⬝ᵥ ones = total(V)
  rw [vecMul_precision hV, dotProduct_comm]

omit [NeZero k] in
private lemma intercept_gram_inv (hV : V.PosDef) :
    ((intercept k)ᵀ * V⁻¹ * intercept k)⁻¹ =
      Matrix.diagonal (fun _ : Fin 1 => total(V)⁻¹) := by
  rw [Matrix.inv_subsingleton]
  simp only [intercept_gram hV, diagonal_apply_eq, Ring.inverse_eq_inv]

private lemma summary_fst (hV : V.PosDef) (y : Fin k → ℝ) :
    (correlatedFixedEffectSummary V hV y).1 = (ones ⬝ᵥ V⁻¹ *ᵥ y) / total(V) := by
  change glsEstimator (intercept k) V y 0 = _
  rw [glsEstimator, glsMatrix, intercept_gram_inv hV, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_diagonal, div_eq_inv_mul]
  rfl

/-- **Precision row-sum formula.** For $k>0$ and positive definite $\Sigma$, let $w$ be the row
sums of $\Sigma^{-1}$. Their sum $d$ is strictly positive and the fixed-effects summary of $y$
can be computed as $(\sum_i w_i y_i/d, d^{-1})$, even if some $w_i$ are nonpositive. -/
theorem correlatedFixedEffectSummary_eq_rowSums (hV : V.PosDef) (y : Fin k → ℝ) :
    0 < ∑ i, precision(V) i ∧
      correlatedFixedEffectSummary V hV y =
        ((∑ i, precision(V) i * y i) / ∑ i, precision(V) i, (∑ i, precision(V) i)⁻¹) := by
  rw [← one_dotProduct (precision(V))]
  refine ⟨total_pos hV, Prod.ext ?_ rfl⟩
  rw [summary_fst hV y, precision_dot hV y]
  rfl

/-- **Mean and variance of the correlated fixed-effects summary.** For $k>0$ square-integrable
coordinates of $Y$ under a probability measure $\mu$, all with mean $\beta$ and covariance
matrix $\Sigma$ positive definite, the pooled estimate has mean $\beta$ and variance the second
component of the summary (independent of the observed values, here taken to be zero). -/
theorem correlatedFixedEffectSummary_moments (hV : V.PosDef) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {Y : α → Fin k → ℝ} {β : ℝ}
    (hL2 : ∀ i, MemLp (fun a => Y a i) 2 μ)
    (hmean : ∀ i, ∫ a, Y a i ∂μ = β)
    (hcov : ∀ i j, cov[fun a => Y a i, fun a => Y a j; μ] = V i j) :
    (∫ a, (correlatedFixedEffectSummary V hV (Y a)).1 ∂μ) = β ∧
      Var[fun a => (correlatedFixedEffectSummary V hV (Y a)).1; μ] =
        (correlatedFixedEffectSummary V hV 0).2 := by
  have hunit := isUnit_XtVinvX_of_linearIndependent (intercept k) V hV intercept_fullRank
  constructor
  · let ε : α → Fin k → ℝ := fun a => Y a - fun _ => β
    have hint (i : Fin k) : Integrable (fun a => Y a i) μ := (hL2 i).integrable (by norm_num)
    have hε (i : Fin k) : Integrable (fun a => ε a i) μ := (hint i).sub (integrable_const β)
    have hεmean (i : Fin k) : ∫ a, ε a i ∂μ = 0 := by
      change (∫ a, Y a i - β ∂μ) = 0
      rw [integral_sub (hint i) (integrable_const β), hmean, integral_const]
      simp
    have hy (a : α) : intercept k *ᵥ (fun _ : Fin 1 => β) + ε a = Y a := by
      rw [intercept_mulVec]
      ext i
      change β + (Y a i - β) = Y a i
      ring
    simpa only [hy, correlatedFixedEffectSummary] using
      integral_glsEstimator_apply hunit (fun _ => β) hε hεmean (0 : Fin 1)
  · have hm : AEMeasurable (fun a => (correlatedFixedEffectSummary V hV (Y a)).1) μ := by
      simp_rw [(correlatedFixedEffectSummary_eq_rowSums hV _).2]
      exact (Finset.aemeasurable_fun_sum _ fun i _ =>
        (hL2 i).aestronglyMeasurable.aemeasurable.const_mul _).div_const _
    rw [← covariance_self hm]
    simpa only [mulVec_zero, zero_add, intercept_gram_inv hV, diagonal_apply_eq,
      correlatedFixedEffectSummary] using
      covariance_glsEstimator hV hunit (0 : Fin 1 → ℝ) hL2 hcov 0 0

/-- **Unique minimum-variance linear unbiased weights.** For $k>0$, positive definite $\Sigma$,
and weights $c$ summing to one, $c^\top\Sigma c$ is at least the fixed-effects variance, with
equality exactly at $\Sigma^{-1}\mathbf 1/(\mathbf 1^\top\Sigma^{-1}\mathbf 1)$. -/
theorem correlatedFixedEffectSummary_blue (hV : V.PosDef) (c : Fin k → ℝ)
    (hc : ∑ i, c i = 1) :
    let v := (correlatedFixedEffectSummary V hV 0).2
    v ≤ c ⬝ᵥ V *ᵥ c ∧
      (c ⬝ᵥ V *ᵥ c = v ↔ c = total(V)⁻¹ • precision(V)) := by
  let A : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ i => c i
  have hA : A * intercept k = 1 := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp [Matrix.mul_apply, A, hc]
  have hunit := isUnit_XtVinvX_of_linearIndependent (intercept k) V hV intercept_fullRank
  have h := aitken hV hunit A hA
  rw [glsMatrix_mul_mul_transpose hV hunit, intercept_gram_inv hV] at h
  have hdiag := h.diag_nonneg (i := (0 : Fin 1))
  have hquad : (A * V * Aᵀ) 0 0 = c ⬝ᵥ V *ᵥ c := by
    rw [dotProduct_mulVec]
    rfl
  change total(V)⁻¹ ≤ c ⬝ᵥ V *ᵥ c ∧ _
  refine ⟨sub_nonneg.mp ?_, ?_⟩
  · simpa only [Matrix.sub_apply, hquad, diagonal_apply_eq] using hdiag
  let w : Fin k → ℝ := total(V)⁻¹ • precision(V)
  change c ⬝ᵥ V *ᵥ c = total(V)⁻¹ ↔ c = w
  have hw : V *ᵥ w = total(V)⁻¹ • ones := by
    dsimp only [w]
    rw [mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv _ hV.det_pos.ne'.isUnit, one_mulVec]
  have hcw : c ⬝ᵥ V *ᵥ w = total(V)⁻¹ := by
    rw [hw, dotProduct_smul, dotProduct_one, hc, smul_eq_mul, mul_one]
  have hww : w ⬝ᵥ V *ᵥ w = total(V)⁻¹ := by
    have hsum : w ⬝ᵥ ones = 1 := by
      dsimp only [w]
      rw [smul_dotProduct, dotProduct_comm (precision(V)) ones, smul_eq_mul,
        inv_mul_cancel₀ (total_pos hV).ne']
    rw [hw, dotProduct_smul, hsum, smul_eq_mul, mul_one]
  have ht : Vᵀ = V := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hV.isHermitian.eq
  have hwc : w ⬝ᵥ V *ᵥ c = total(V)⁻¹ :=
    (by simpa only [ht] using dotProduct_transpose_mulVec V w c : _ = c ⬝ᵥ V *ᵥ w).trans hcw
  have hgap : (c - w) ⬝ᵥ V *ᵥ (c - w) = c ⬝ᵥ V *ᵥ c - total(V)⁻¹ := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hcw, hwc, hww]
    ring
  constructor
  · intro heq
    by_contra hne
    have hp := hV.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [star_trivial, hgap, heq, sub_self] at hp
    exact (lt_irrefl 0) hp
  · rintro rfl
    exact hww

/-- **Positive working variances.** For $k>0$ and positive definite $\Sigma$, if every precision
row sum $w_i$ is positive, the working variances $1/w_i$ yield the same pooled estimate and
reciprocal total precision as the correlated fixed-effects summary. No claim of independence is
made. -/
theorem correlatedFixedEffectSummary_workingVariances (hV : V.PosDef)
    (hw : ∀ i, 0 < precision(V) i) (y : Fin k → ℝ) :
    correlatedFixedEffectSummary V hV y =
      ((∑ i, inverseVarianceWeights (fun j => (precision(V) j)⁻¹) i * y i),
        (∑ i, precision(V) i)⁻¹) ∧ ∀ i, 0 < (precision(V) i)⁻¹ := by
  refine ⟨?_, fun i => inv_pos.mpr (hw i)⟩
  rw [sum_inverseVarianceWeights_mul, (correlatedFixedEffectSummary_eq_rowSums hV y).2]
  simp only [inv_inv]

/-- **Diagonal covariance.** For $k>0$ and a positive definite diagonal covariance with diagonal
$v$, the fixed-effects summary is the inverse-variance-weighted estimate and the reciprocal of
the total inverse variance. -/
theorem correlatedFixedEffectSummary_diagonal (v : Fin k → ℝ)
    (hv : (Matrix.diagonal v).PosDef) (y : Fin k → ℝ) :
    correlatedFixedEffectSummary (Matrix.diagonal v) hv y =
      ((∑ i, inverseVarianceWeights v i * y i), (∑ i, (v i)⁻¹)⁻¹) := by
  have hu : IsUnit v := Matrix.isUnit_diagonal.mp hv.isUnit
  have hpointwise (i : Fin k) : (Ring.inverse v) i = (v i)⁻¹ := by
    have hi : (Ring.inverse v) i * v i = 1 := congrFun (Ring.inverse_mul_cancel v hu) i
    rw [← one_div]
    exact (eq_div_iff ((Matrix.posDef_diagonal_iff.mp hv i).ne')).mpr hi
  rw [sum_inverseVarianceWeights_mul, (correlatedFixedEffectSummary_eq_rowSums hv y).2,
    Matrix.inv_diagonal]
  simp [mulVec_diagonal, hpointwise]

section Gaussian

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {Y : α → EuclideanSpace ℝ (Fin k)}

/-- **Gaussian law of the pooled fixed-effects estimate.** For $k>0$, if the joint law of $Y$
is Gaussian with common coordinate mean $\beta$ and positive definite covariance $\Sigma$,
then the pooled estimate is Gaussian with mean $\beta$ and variance the second component of the
summary. -/
theorem hasLaw_correlatedFixedEffectSummary (hV : V.PosDef) {β : ℝ}
    (hY : HasLaw Y (multivariateGaussian (toLp 2 (fun _ => β)) V) μ) :
    HasLaw (fun a => (correlatedFixedEffectSummary V hV (ofLp (Y a))).1)
      (gaussianReal β (correlatedFixedEffectSummary V hV 0).2.toNNReal) μ := by
  let ν := multivariateGaussian (toLp 2 (fun _ => β)) V
  have hcoord (i : Fin k) : HasLaw (fun x : EuclideanSpace ℝ (Fin k) => x i)
      (gaussianReal β (V i i).toNNReal) ν :=
    (measurePreserving_eval_multivariateGaussian (μ := toLp 2 (fun _ : Fin k => β))
      (i := i) hV.posSemidef).hasLaw
  let f : EuclideanSpace ℝ (Fin k) → ℝ := fun x =>
    (correlatedFixedEffectSummary V hV (ofLp x)).1
  let L := innerSL ℝ (toLp 2 (total(V)⁻¹ • precision(V)))
  have hL : (L : EuclideanSpace ℝ (Fin k) → ℝ) = f := by
    funext x
    change innerSL ℝ _ x = (correlatedFixedEffectSummary V hV (ofLp x)).1
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    change ofLp x ⬝ᵥ star (total(V)⁻¹ • precision(V)) = _
    rw [star_trivial, dotProduct_comm, smul_dotProduct, smul_eq_mul, ← precision_dot hV,
      summary_fst hV, div_eq_inv_mul]
  obtain ⟨hmean, hvar⟩ := correlatedFixedEffectSummary_moments hV
    (μ := ν) (Y := ofLp) (fun i => (hcoord i).memLp (memLp_id_gaussianReal 2))
    (fun i => (hcoord i).integral_eq.trans integral_id_gaussianReal)
    (covariance_eval_multivariateGaussian hV.posSemidef)
  have hf : HasLaw f (gaussianReal β (correlatedFixedEffectSummary V hV 0).2.toNNReal) ν := by
    rw [← hL]
    refine ⟨L.continuous.aemeasurable, ?_⟩
    rw [IsGaussian.map_eq_gaussianReal, hL, hmean, hvar]
  exact hf.fun_comp hY

/-- **Standard normal null law.** For $k>0$, if the joint law of $Y$ is Gaussian with zero mean
and positive definite covariance $\Sigma$, the pooled estimate divided by its standard error
has the standard normal law. -/
theorem hasLaw_correlatedFixedEffectSummary_null (hV : V.PosDef)
    (hY : HasLaw Y (multivariateGaussian 0 V) μ) :
    HasLaw (fun a => (correlatedFixedEffectSummary V hV (ofLp (Y a))).1 /
      √(correlatedFixedEffectSummary V hV 0).2) (gaussianReal 0 1) μ := by
  let v := (correlatedFixedEffectSummary V hV 0).2
  have hv : 0 < v := inv_pos.mpr (total_pos hV)
  let c := NNReal.mk ((√v)⁻¹ ^ 2) (sq_nonneg _)
  have hscale : c * v.toNNReal = 1 := by
    apply NNReal.eq
    change (√v)⁻¹ ^ 2 * (v.toNNReal : ℝ) = 1
    rw [Real.coe_toNNReal _ hv.le, inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  have h := gaussianReal_const_mul (hasLaw_correlatedFixedEffectSummary hV (β := 0) hY) (√v)⁻¹
  change HasLaw _ (gaussianReal ((√v)⁻¹ * 0) _) μ at h
  rw [hscale, mul_zero] at h
  simpa only [div_eq_inv_mul] using h

end Gaussian

/-- **Generalized least-squares residual gap.** For $k>0$ and positive definite $\Sigma$, the
precision quadratic of the residual at common mean $b$ exceeds the residual quadratic at the
pooled estimate by $d(b-\hat\beta)^2$, where $d=\mathbf 1^\top\Sigma^{-1}\mathbf 1$. -/
theorem correlatedFixedEffectSummary_quadraticGap (hV : V.PosDef) (y : Fin k → ℝ) (b : ℝ) :
    let a := (correlatedFixedEffectSummary V hV y).1
    let r := fun t : ℝ => y - t • ones
    r b ⬝ᵥ V⁻¹ *ᵥ r b - r a ⬝ᵥ V⁻¹ *ᵥ r a = total(V) * (b - a) ^ 2 := by
  dsimp only
  have hexpand (t : ℝ) : (y - t • ones) ⬝ᵥ V⁻¹ *ᵥ (y - t • ones) =
      y ⬝ᵥ V⁻¹ *ᵥ y - 2 * t * (ones ⬝ᵥ V⁻¹ *ᵥ y) + t ^ 2 * total(V) := by
    have hcross : y ⬝ᵥ V⁻¹ *ᵥ ones = ones ⬝ᵥ V⁻¹ *ᵥ y := by
      rw [precision_dot hV, dotProduct_comm]
    rw [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross]
    ring
  rw [hexpand, hexpand, summary_fst hV y]
  field_simp [(total_pos hV).ne']
  ring

/-- **Unique Gaussian maximum-likelihood estimate.** For $k>0$ and fixed positive definite
covariance $\Sigma$, at any observed vector $y$ the Gaussian density with a scalar common mean is
strictly larger at the pooled estimate than at any other common mean. -/
theorem correlatedFixedEffectSummary_mle (hV : V.PosDef) (y : Fin k → ℝ) {b : ℝ}
    (hb : b ≠ (correlatedFixedEffectSummary V hV y).1) :
    MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 (b • ones)) V (toLp 2 y) <
      MetaMathlibExt.multivariateGaussianPDFReal
        (toLp 2 ((correlatedFixedEffectSummary V hV y).1 • ones)) V (toLp 2 y) := by
  apply (Real.log_lt_log_iff (MetaMathlibExt.multivariateGaussianPDFReal_pos _ hV _)
    (MetaMathlibExt.multivariateGaussianPDFReal_pos _ hV _)).mp
  rw [MetaMathlibExt.log_multivariateGaussianPDFReal _ hV,
    MetaMathlibExt.log_multivariateGaussianPDFReal _ hV]
  have hgap := correlatedFixedEffectSummary_quadraticGap hV y b
  dsimp only at hgap
  have hpos := mul_pos (total_pos hV) (sq_pos_of_ne_zero (sub_ne_zero.mpr hb))
  change _ - (y - b • ones) ⬝ᵥ V⁻¹ *ᵥ (y - b • ones) / 2 <
    _ - (y - (correlatedFixedEffectSummary V hV y).1 • ones) ⬝ᵥ
      V⁻¹ *ᵥ (y - (correlatedFixedEffectSummary V hV y).1 • ones) / 2
  linarith

/-- **Existence of positive working variances.** For $k>0$ and positive definite $\Sigma$,
positive working variances reproduce both components of the correlated summary for every $y$
if and only if all row sums of $\Sigma^{-1}$ are strictly positive. -/
theorem exists_workingVariances_iff (hV : V.PosDef) :
    (∃ v : Fin k → ℝ, (∀ i, 0 < v i) ∧ ∀ y,
      correlatedFixedEffectSummary V hV y =
        ((∑ i, inverseVarianceWeights v i * y i), (∑ i, (v i)⁻¹)⁻¹)) ↔
      ∀ i, 0 < precision(V) i := by
  constructor
  · rintro ⟨v, hv, h⟩ i
    have hi := congrArg Prod.fst (h (Pi.single i 1))
    rw [(correlatedFixedEffectSummary_eq_rowSums hV _).2, sum_inverseVarianceWeights_mul] at hi
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at hi
    have hs : 0 < ∑ j, (v j)⁻¹ :=
      Finset.sum_pos (fun j _ => inv_pos.mpr (hv j)) ⟨i, Finset.mem_univ i⟩
    apply (div_pos_iff_of_pos_right (correlatedFixedEffectSummary_eq_rowSums hV 0).1).mp
    rw [hi]
    exact div_pos (inv_pos.mpr (hv i)) hs
  · intro hw
    refine ⟨fun i => (precision(V) i)⁻¹, fun i => inv_pos.mpr (hw i), fun y => ?_⟩
    simpa only [inv_inv] using (correlatedFixedEffectSummary_workingVariances hV hw y).1

/-- **Positive definiteness does not imply positive working variances.** The matrix with
rows $(1,3/2)$ and $(3/2,4)$ is positive definite but its second precision row sum is $-2/7$. -/
theorem posDef_with_negative_precision_rowSum :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3 / 2; 3 / 2, 4]
    S.PosDef ∧ (S⁻¹ *ᵥ (1 : Fin 2 → ℝ)) 1 = -2 / 7 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3 / 2; 3 / 2, 4]
  change S.PosDef ∧ (S⁻¹ *ᵥ (1 : Fin 2 → ℝ)) 1 = -2 / 7
  constructor
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [S, Matrix.conjTranspose_apply]
    · intro x hx
      rw [star_trivial]
      have hq : x ⬝ᵥ S *ᵥ x = (x 0 + 3 / 2 * x 1) ^ 2 + 7 / 4 * (x 1) ^ 2 := by
        norm_num [S, mulVec, dotProduct, Fin.sum_univ_two]
        ring
      rw [hq]
      by_cases h : x 1 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro h0
          exact hx (funext fun i => by fin_cases i <;> assumption)
        simpa [h] using sq_pos_of_ne_zero hx0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num) (sq_pos_of_ne_zero h))
  · have hInv : S⁻¹ = !![16 / 7, -6 / 7; -6 / 7, 4 / 7] := by
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    norm_num [hInv, mulVec, dotProduct, Fin.sum_univ_two]

end MathlibExt.Probability.Statistics.MetaAnalysis
