/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.BayesABPriors
public import Domains.Biology.StatisticalGenetics.GenomicPrediction
public import Domains.Biology.StatisticalGenetics.PolygenicRiskScore
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Posterior

/-!
# SBayesR likelihood and Bayesian hierarchy

SBayesR (Lloyd-Jones et al., 2019) fits a Bayesian multiple regression to GWAS summary
statistics. The marginal estimates `b = D⁻¹ Xᵀ y` of the working regression `y = Xβ + ε`,
`ε ~ N(0, σ²ε I)`, are Gaussian with mean `D⁻¹ᐟ² B D¹ᐟ² β` and covariance `σ²ε D⁻¹ᐟ² B D⁻¹ᐟ²`,
where `D = diag(XᵀX)` and `B = D⁻¹ᐟ² XᵀX D⁻¹ᐟ²` is the LD matrix. The reference likelihoods replace
`B` by a reference LD matrix `B̂` and `D` by a reconstructed or sample-size diagonal. Marker
effects get the BayesR mixture prior given the effect variance, and both variances get scaled
inverse chi-square priors.

## Main results

* `summary_likelihood_bayesr`: the LD-matrix identities, the Gaussian law of the marginal
  estimates (singular LD matrices included), the reference likelihoods, the BayesR prior, and
  for the exact and both reference likelihoods Bayes' formula for the joint posterior, its
  effect marginal and the invariance of the full-conditional Gibbs updates, together with the
  genetic variance and SNP heritability at each state.

## Implementation notes

The definitions keep the names, the namespace and the docstrings they had as wanted statements,
and the statement of `summary_likelihood_bayesr` is unchanged. The proof is derived here.

* The law of the marginal estimates is the image of a Gaussian under an affine map. Images of
  the standard Gaussian under affine matrix maps are identified by their characteristic
  functions.
* Every likelihood has, at residual variance `s > 0`, the form `N(Σ v, s Σ)` with `Σ` positive
  semidefinite. Such a law is absolutely continuous with respect to `N(0, Σ)`, the likelihood at
  zero effects and unit variances: both are images, under the square root of `Σ`, of a shifted
  and scaled standard Gaussian and of the standard Gaussian. The scaled inverse chi-square prior
  makes the residual variance positive almost surely.
* With a dominating likelihood, the normalized likelihood times the prior has the joint law of
  the posterior, so it is the posterior almost everywhere (Mathlib's
  `ProbabilityTheory.ae_eq_posterior_of_compProd_eq`). A full-conditional Gibbs update is the
  posterior of the map that forgets one coordinate, so it preserves the target
  (`ProbabilityTheory.posterior_comp_self`) and keeps the retained coordinates
  (`ProbabilityTheory.deterministic_comp_posterior`).

## References

* L. R. Lloyd-Jones, J. Zeng, J. Sidorenko et al., "Improved polygenic prediction by Bayesian
  multiple regression on summary statistics", Nature Communications 10 (2019), 5086,
  https://doi.org/10.1038/s41467-019-12653-0: Methods, "SBayesR model overview", Equations
  1–10, and "Reference LD matrix construction".
-/

@[expose] public section

namespace WantedExt.Biology.SBayesRWanted

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal
open MathlibExt.Biology.StatisticalGenetics
open MathlibExt.Probability.FiniteProbability
open Domains.Biology.StatisticalGenetics.BayesABPriors (scaledInverseChiSquare)

/-- Marker effects, effect variance, and residual variance. -/
abbrev State (p : ℕ) := (Fin p → ℝ) × ℝ × ℝ

/-- The BayesR prior of one marker effect given the effect variance `v`: the mixture
`∑ c, π c • N(0, γ c * v)` of centered Gaussians, with weights `π c` and variance multipliers
`γ c`; a component with `γ c * v = 0` is the point mass at `0`. Negative weights are read as `0`
(`ENNReal.ofReal`) and negative variances as `0` (`Real.toNNReal`). -/
noncomputable def markerPrior {C : ℕ} (π γ : Fin C → ℝ) (v : ℝ) : Measure ℝ :=
  ∑ c, ENNReal.ofReal (π c) • gaussianReal 0 (Real.toNNReal (γ c * v))

/-- The diagonal square root of a positive Gram diagonal. -/
noncomputable def halfDiag {p : ℕ} (d : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  diagonal (fun j => Real.sqrt (d j))

/-- The diagonal matrix with entries `(Real.sqrt (d j))⁻¹`: `D⁻¹ᐟ²`, the inverse of
`halfDiag d`, when every `d j` is positive; an entry with `d j ≤ 0` is `0`. -/
noncomputable def invHalfDiag {p : ℕ} (d : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  diagonal (fun j => (Real.sqrt (d j))⁻¹)

/-- The summary-statistic likelihood with a supplied diagonal `d` and LD matrix `B`: given
`θ = (β, σ²β, σ²ε)`, the multivariate Gaussian law `N(D⁻¹ᐟ² B D¹ᐟ² β, σ²ε D⁻¹ᐟ² B D⁻¹ᐟ²)`
with `D¹ᐟ² = halfDiag d` and `D⁻¹ᐟ² = invHalfDiag d`. A negative `σ²ε` is read as `0`, and for
a covariance that is not positive semidefinite `multivariateGaussian` is the point mass at the
mean. -/
noncomputable def referenceLikelihood {p : ℕ} (d : Fin p → ℝ)
    (B : Matrix (Fin p) (Fin p) ℝ) : Kernel (State p) (EuclideanSpace ℝ (Fin p)) where
  toFun θ := multivariateGaussian
    (toEuclideanLin (invHalfDiag d * B * halfDiag d) (toLp 2 θ.1))
    ((max θ.2.2 0) • (invHalfDiag d * B * invHalfDiag d))
  measurable' := by fun_prop

instance {p : ℕ} (d : Fin p → ℝ) (B : Matrix (Fin p) (Fin p) ℝ) :
    IsMarkovKernel (referenceLikelihood d B) := by
  constructor
  intro θ
  change IsProbabilityMeasure (multivariateGaussian _ _)
  infer_instance

/-- Keep every Gibbs coordinate except the selected marker or variance. -/
noncomputable def retain {p : ℕ} (j : Fin (p + 2)) (θ : State p) : State p :=
  if h : j.val < p then (Function.update θ.1 ⟨j.val, h⟩ 0, θ.2)
  else if j.val = p then (θ.1, 0, θ.2.2) else (θ.1, θ.2.1, 0)

/-- The deterministic observation of all coordinates retained by a Gibbs update. -/
noncomputable def retainKernel {p : ℕ} (j : Fin (p + 2)) : Kernel (State p) (State p) :=
  Kernel.deterministic (retain j) (by unfold retain; split_ifs <;> fun_prop)

instance {p : ℕ} (j : Fin (p + 2)) : IsMarkovKernel (retainKernel j) := by
  unfold retainKernel
  infer_instance

/-- Resample the selected coordinate from its full conditional under the target measure. -/
noncomputable def gibbsUpdate {p : ℕ} (μ : Measure (State p)) [IsFiniteMeasure μ]
    (j : Fin (p + 2)) : Kernel (State p) (State p) :=
  (retainKernel j)†μ ∘ₖ retainKernel j

/-- The Bayesian inference statement for a prior `μ` and a likelihood kernel `κ`: with `ℓ θ b`
the density of `κ θ` with respect to `κ (0, 1, 1)` (the likelihood at zero effects and unit
variances) and `Z b = ∫⁻ ℓ θ b ∂μ`, for almost every `b` under the prior predictive `κ ∘ₘ μ`:
`0 < Z b < ∞`; the posterior `(κ†μ) b` is `μ` with density `ℓ θ b / Z b`, and so is its marginal
on the marker effects; and for each coordinate `j` (each marker effect and both variances)
`gibbsUpdate ((κ†μ) b) j` leaves the posterior invariant and, almost surely, leaves every other
coordinate unchanged. -/
noncomputable def inferenceSpec {p : ℕ} (μ : Measure (State p)) [IsProbabilityMeasure μ]
    (κ : Kernel (State p) (EuclideanSpace ℝ (Fin p))) [IsMarkovKernel κ] : Prop :=
  let ℓ := κ.rnDeriv (Kernel.const (State p) (κ (0, 1, 1)))
  let Z := fun b => ∫⁻ θ, ℓ θ b ∂μ
  ∀ᵐ b ∂(κ ∘ₘ μ),
    0 < Z b ∧ Z b < ∞ ∧
    (κ†μ) b = μ.withDensity (fun θ => ℓ θ b / Z b) ∧
    ((κ†μ) b).map Prod.fst =
      (μ.withDensity (fun θ => ℓ θ b / Z b)).map Prod.fst ∧
    (∀ j : Fin (p + 2),
      gibbsUpdate ((κ†μ) b) j ∘ₘ (κ†μ) b = (κ†μ) b ∧
      ∀ᵐ θ ∂(κ†μ) b,
        (gibbsUpdate ((κ†μ) b) j θ).map (retain j) = Measure.dirac (retain j θ))

/-- SNP heritability at a state `θ = (β, σ²β, σ²ε)`: the share `σ²g / (σ²g + σ²ε)` of the genetic
variance `σ²g`, the sample variance of `Xβ` with divisor `n - 1`. -/
noncomputable def snpHeritability {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (θ : State p) : ℝ :=
  sampleVarUnbiased (X *ᵥ θ.1) / (sampleVarUnbiased (X *ᵥ θ.1) + θ.2.2)

end WantedExt.Biology.SBayesRWanted

end

namespace WantedExt.Biology.SBayesRWanted

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal
open MathlibExt.Biology.StatisticalGenetics
open MathlibExt.Probability.FiniteProbability
open Domains.Biology.StatisticalGenetics.BayesABPriors (scaledInverseChiSquare)

section Gauss

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

omit [DecidableEq ι] in
lemma real_inner_euclid (x y : EuclideanSpace ℝ ι) : inner ℝ x y = ofLp x ⬝ᵥ ofLp y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

omit [DecidableEq ι'] in
/-- The image of the standard Gaussian under an affine matrix map. -/
lemma map_affine_stdGaussian (m : EuclideanSpace ℝ ι) (M : Matrix ι ι' ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι')).map (fun x => m + toLp 2 (M *ᵥ ofLp x)) =
      multivariateGaussian m (M * Mᵀ) := by
  have hS : (M * Mᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M
  have hmeas : Measurable fun x : EuclideanSpace ℝ ι' => m + toLp 2 (M *ᵥ ofLp x) := by
    fun_prop
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_multivariateGaussian hS, charFun_apply, integral_map hmeas.aemeasurable
    (by fun_prop)]
  have key : ∀ x : EuclideanSpace ℝ ι', inner ℝ (m + toLp 2 (M *ᵥ ofLp x)) t =
      inner ℝ m t + inner ℝ x (toLp 2 (Mᵀ *ᵥ ofLp t)) := by
    intro x
    simp only [inner_add_left, real_inner_euclid]
    rw [dotProduct_mulVec, vecMul_transpose]
  simp_rw [key, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_const_mul, ← charFun_apply, charFun_stdGaussian]
  rw [← Complex.exp_add]
  congr 1
  have hn : ‖toLp 2 (Mᵀ *ᵥ ofLp t)‖ ^ 2 = ofLp t ⬝ᵥ (M * Mᵀ) *ᵥ ofLp t := by
    rw [← real_inner_self_eq_norm_sq, real_inner_euclid]
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact dotProduct_comm _ _
  rw [real_inner_comm, ← hn]
  push_cast
  ring

end Gauss

section AC

lemma pi_fin_ac : ∀ {k : ℕ} {μ ν : Fin k → Measure ℝ} [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)], (∀ i, μ i ≪ ν i) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  | k + 1, μ, ν, _, _, h => by
    have e1 := (measurePreserving_piFinSuccAbove μ 0).map_eq
    have e2 := (measurePreserving_piFinSuccAbove ν 0).map_eq
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have h1 : Measure.pi μ =
        ((μ 0).prod (Measure.pi fun j => μ (Fin.succAbove 0 j))).map e.symm := by
      rw [← e1, Measure.map_map e.symm.measurable e.measurable]; simp
    have h2 : Measure.pi ν =
        ((ν 0).prod (Measure.pi fun j => ν (Fin.succAbove 0 j))).map e.symm := by
      rw [← e2, Measure.map_map e.symm.measurable e.measurable]; simp
    rw [h1, h2]
    exact ((h 0).prod (pi_fin_ac (fun j => h _))).map e.symm.measurable

lemma gaussian_affine_ac (a c : ℝ) (hc : c ≠ 0) :
    (gaussianReal 0 1).map (fun t => a + c * t) ≪ gaussianReal 0 1 := by
  have : (fun t : ℝ => a + c * t) = (fun t => a + t) ∘ (fun t => c * t) := rfl
  rw [this, ← Measure.map_map (measurable_const_add a) (measurable_const_mul c),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  refine (gaussianReal_absolutelyContinuous _ ?_).trans
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  rw [mul_one]
  intro h
  have hzero : c ^ 2 = 0 := by
    simpa using congrArg (fun x : NNReal => (x : ℝ)) h
  exact hc ((pow_eq_zero_iff two_ne_zero).mp hzero)

lemma stdGaussian_shift_ac {k : ℕ} (a : EuclideanSpace ℝ (Fin k)) {c : ℝ} (hc : c ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun x => a + c • x) ≪
      stdGaussian (EuclideanSpace ℝ (Fin k)) := by
  rw [← map_pi_eq_stdGaussian]
  have hcomp : (fun x : EuclideanSpace ℝ (Fin k) => a + c • x) ∘ toLp 2 =
      toLp 2 ∘ (fun (y : Fin k → ℝ) i => (fun t => ofLp a i + c * t) (y i)) := by
    funext y; ext i; simp
  rw [Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.pi_map_pi (f := fun i t => ofLp a i + c * t) (fun i => by fun_prop)]
  exact (pi_fin_ac (fun i => gaussian_affine_ac _ c hc)).map (by fun_prop)

end AC

section GaussAC

open scoped MatrixOrder

variable {k : ℕ}

lemma sqrt_transpose {S : Matrix (Fin k) (Fin k) ℝ} : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  have h := (CFC.sqrt_nonneg S).isSelfAdjoint
  rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- `N(Σ v, s Σ) ≪ N(0, Σ)` for positive semidefinite `Σ` and `s > 0`. -/
lemma mvg_ac {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) {s : ℝ} (hs : 0 < s)
    (v : Fin k → ℝ) :
    multivariateGaussian (toLp 2 (S *ᵥ v)) (s • S) ≪ multivariateGaussian 0 S := by
  set A := CFC.sqrt S
  have hAA : A * A = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hAt : Aᵀ = A := sqrt_transpose
  have hM : (Real.sqrt s • A) * (Real.sqrt s • A)ᵀ = s • S := by
    rw [transpose_smul, hAt, smul_mul_smul_comm, hAA, Real.mul_self_sqrt hs.le]
  rw [← hM, ← map_affine_stdGaussian]
  have h0 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) S =
      (stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun x => toLp 2 (A *ᵥ ofLp x)) := by
    rw [multivariateGaussian]
    congr 1
    funext x
    apply WithLp.ofLp_injective
    rw [zero_add, ofLp_toEuclideanCLM, ofLp_toLp]
  rw [h0]
  have hf : (fun x : EuclideanSpace ℝ (Fin k) =>
      toLp 2 (S *ᵥ v) + toLp 2 ((Real.sqrt s • A) *ᵥ ofLp x)) =
      (fun x => toLp 2 (A *ᵥ ofLp x)) ∘ (fun x => toLp 2 (A *ᵥ v) + Real.sqrt s • x) := by
    funext x
    simp only [Function.comp_apply, ofLp_add, ofLp_smul, mulVec_add, mulVec_mulVec, hAA,
      smul_mulVec, mulVec_smul, toLp_add]
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop)]
  exact (stdGaussian_shift_ac _ (Real.sqrt_pos.2 hs).ne').map (by fun_prop)

end GaussAC

section Diag

variable {p : ℕ} {d : Fin p → ℝ}

lemma invHalfDiag_mul_halfDiag (hd : ∀ j, 0 < d j) : invHalfDiag d * halfDiag d = 1 := by
  rw [invHalfDiag, halfDiag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext j
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 (hd j)).ne'

lemma halfDiag_mul_halfDiag (hd : ∀ j, 0 < d j) : halfDiag d * halfDiag d = diagonal d := by
  rw [halfDiag, diagonal_mul_diagonal]
  congr 1; funext j
  exact Real.mul_self_sqrt (hd j).le

lemma invHalfDiag_mul_invHalfDiag (hd : ∀ j, 0 < d j) :
    invHalfDiag d * invHalfDiag d = diagonal (fun j => (d j)⁻¹) := by
  rw [invHalfDiag, diagonal_mul_diagonal]
  congr 1; funext j
  rw [← mul_inv, Real.mul_self_sqrt (hd j).le]

lemma invHalfDiag_transpose : (invHalfDiag d)ᵀ = invHalfDiag d := by
  rw [invHalfDiag, diagonal_transpose]

lemma posSemidef_invHalfDiag_conj {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) :
    (invHalfDiag d * B * invHalfDiag d).PosSemidef := by
  have := hB.conjTranspose_mul_mul_same (invHalfDiag d)
  rwa [conjTranspose_eq_transpose_of_trivial, invHalfDiag_transpose] at this

lemma mean_eq_cov_mulVec (hd : ∀ j, 0 < d j) (B : Matrix (Fin p) (Fin p) ℝ) (β : Fin p → ℝ) :
    (invHalfDiag d * B * halfDiag d) *ᵥ β =
      (invHalfDiag d * B * invHalfDiag d) *ᵥ ((halfDiag d * halfDiag d) *ᵥ β) := by
  rw [mulVec_mulVec]
  congr 1
  rw [Matrix.mul_assoc (invHalfDiag d * B) (invHalfDiag d), ← Matrix.mul_assoc (invHalfDiag d),
    invHalfDiag_mul_halfDiag hd, Matrix.one_mul]

/-- The Gaussian likelihoods are absolutely continuous with respect to the one at zero effects
and unit residual variance. -/
lemma gauss_lik_ac (hd : ∀ j, 0 < d j) {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef)
    {s : ℝ} (hs : 0 < s) (β : Fin p → ℝ) :
    multivariateGaussian (toEuclideanLin (invHalfDiag d * B * halfDiag d) (toLp 2 β))
        (s • (invHalfDiag d * B * invHalfDiag d)) ≪
      multivariateGaussian (toEuclideanLin (invHalfDiag d * B * halfDiag d) (toLp 2 0))
        ((1 : ℝ) • (invHalfDiag d * B * invHalfDiag d)) := by
  have h0 : toEuclideanLin (invHalfDiag d * B * halfDiag d) (toLp 2 (0 : Fin p → ℝ)) = 0 := by
    rw [toLp_zero, map_zero]
  rw [h0, one_smul, toLpLin_toLp, mean_eq_cov_mulVec hd]
  exact mvg_ac (posSemidef_invHalfDiag_conj hB) hs _

end Diag

section Bayes

variable {p : ℕ}

lemma measurable_retain (j : Fin (p + 2)) : Measurable (retain (p := p) j) := by
  unfold retain; split_ifs <;> fun_prop

lemma gibbs_props (ν : Measure (State p)) [IsProbabilityMeasure ν] (j : Fin (p + 2)) :
    gibbsUpdate ν j ∘ₘ ν = ν ∧
      ∀ᵐ θ ∂ν, (gibbsUpdate ν j θ).map (retain j) = Measure.dirac (retain j θ) := by
  constructor
  · rw [gibbsUpdate, ← Measure.comp_assoc, posterior_comp_self]
  · have h := deterministic_comp_posterior (μ := ν) (measurable_retain j)
    have h' := ae_of_ae_map (measurable_retain j).aemeasurable h
    filter_upwards [h'] with θ hθ
    have e1 : gibbsUpdate ν j θ = ((retainKernel j)†ν) (retain j θ) := by
      rw [gibbsUpdate, Kernel.comp_apply]
      change (Kernel.deterministic (retain j) (measurable_retain j) θ).bind _ = _
      rw [Kernel.deterministic_apply, Measure.dirac_bind (Kernel.measurable _)]
    rw [e1]
    rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply _ (measurable_retain j),
      Kernel.id_apply] at hθ
    exact hθ

end Bayes

section BayesFormula

variable {p : ℕ}

/-- **Bayes' formula with a dominating likelihood.** -/
theorem inferenceSpec_of_ac (μ : Measure (State p)) [IsProbabilityMeasure μ]
    (κ : Kernel (State p) (EuclideanSpace ℝ (Fin p))) [IsMarkovKernel κ]
    (hac : ∀ᵐ θ ∂μ, κ θ ≪ κ (0, 1, 1)) : inferenceSpec μ κ := by
  unfold inferenceSpec
  intro ℓ Z
  set ν := κ (0, 1, 1) with hν
  have hℓm : Measurable (Function.uncurry ℓ) := Kernel.measurable_rnDeriv _ _
  have hℓm' : Measurable fun q : EuclideanSpace ℝ (Fin p) × State p => ℓ q.2 q.1 :=
    hℓm.comp measurable_swap
  have hZm : Measurable Z := hℓm'.lintegral_prod_right'
  -- the likelihood densities
  have hset : ∀ᵐ θ ∂μ, ∀ s, MeasurableSet s → κ θ s = ∫⁻ b in s, ℓ θ b ∂ν := by
    filter_upwards [hac] with θ hθ s hs
    exact (Kernel.setLIntegral_rnDeriv (κ := κ) (η := Kernel.const _ ν) hθ hs).symm
  -- the prior predictive
  have hpred : κ ∘ₘ μ = ν.withDensity Z := by
    ext s hs
    rw [Measure.bind_apply hs κ.aemeasurable, withDensity_apply _ hs]
    calc ∫⁻ θ, κ θ s ∂μ = ∫⁻ θ, ∫⁻ b in s, ℓ θ b ∂ν ∂μ :=
          lintegral_congr_ae (by filter_upwards [hset] with θ h using h s hs)
      _ = ∫⁻ b in s, ∫⁻ θ, ℓ θ b ∂μ ∂ν := lintegral_lintegral_swap hℓm.aemeasurable
  have hZint : ∫⁻ b, Z b ∂ν = 1 := by
    have h := congrArg (fun m : Measure _ => m Set.univ) hpred
    simp only [measure_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    exact h.symm
  have hZlt : ∀ᵐ b ∂ν, Z b < ∞ := ae_lt_top hZm (by rw [hZint]; exact ENNReal.one_ne_top)
  have hac' : κ ∘ₘ μ ≪ ν := hpred ▸ withDensity_absolutelyContinuous _ _
  have hZpos : ∀ᵐ b ∂(κ ∘ₘ μ), 0 < Z b := by
    rw [hpred, ae_withDensity_iff hZm]
    exact Filter.Eventually.of_forall (fun b hb => pos_iff_ne_zero.2 hb)
  have hZfin : ∀ᵐ b ∂(κ ∘ₘ μ), Z b < ∞ := hac'.ae_le hZlt
  -- the candidate posterior
  set g : EuclideanSpace ℝ (Fin p) → State p → ℝ≥0∞ :=
    fun b θ => if 0 < Z b ∧ Z b < ∞ then ℓ θ b / Z b else 0 with hg
  have hgm : Measurable (Function.uncurry g) := by
    refine Measurable.ite ?_ (hℓm'.div (hZm.comp measurable_fst)) measurable_const
    exact (measurableSet_lt measurable_const (hZm.comp measurable_fst)).inter
      (measurableSet_lt (hZm.comp measurable_fst) measurable_const)
  set η := (Kernel.const (EuclideanSpace ℝ (Fin p)) μ).withDensity g with hηdef
  have hη : ∀ b, η b = μ.withDensity (g b) := fun b => by
    rw [hηdef, Kernel.withDensity_apply _ hgm, Kernel.const_apply]
  have hηs : ∀ b s, MeasurableSet s → η b s = ∫⁻ θ in s, g b θ ∂μ := fun b s hs => by
    rw [hη, withDensity_apply _ hs]
  have hgb : ∀ b, Measurable (g b) := fun b => hgm.comp (measurable_const.prodMk measurable_id)
  have hdiv : ∀ b (s : Set (State p)),
      ∫⁻ θ in s, ℓ θ b / Z b ∂μ = (∫⁻ θ in s, ℓ θ b ∂μ) / Z b := fun b s => by
    simp_rw [div_eq_mul_inv]
    exact lintegral_mul_const'' _ (hℓm.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hfinite : IsFiniteKernel η := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun b => ?_⟩⟩
    rw [hηs b _ MeasurableSet.univ, Measure.restrict_univ]
    by_cases hb : 0 < Z b ∧ Z b < ∞
    · simp only [hg, hb.1, hb.2, and_self, ↓reduceIte]
      have := hdiv b Set.univ
      simp only [Measure.restrict_univ] at this
      rw [this, ENNReal.div_self hb.1.ne' hb.2.ne]
    · simp only [hg, hb, ↓reduceIte, lintegral_zero, zero_le]
  -- the joint laws agree
  have hcomp : (κ ∘ₘ μ) ⊗ₘ η = (μ ⊗ₘ κ).map Prod.swap := by
    refine Measure.ext_prod (fun {t s} ht hs => ?_)
    rw [Measure.compProd_apply_prod ht hs, Measure.map_apply measurable_swap (ht.prod hs),
      Set.preimage_swap_prod, Measure.compProd_apply_prod hs ht, hpred,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hZm (Kernel.measurable_coe η hs) ht]
    calc ∫⁻ b in t, (Z * fun b => η b s) b ∂ν = ∫⁻ b in t, ∫⁻ θ in s, ℓ θ b ∂μ ∂ν := by
          refine setLIntegral_congr_fun_ae ht ?_
          filter_upwards [hZlt] with b hb _
          simp only [Pi.mul_apply]
          rw [hηs b s hs]
          by_cases hz : Z b = 0
          · rw [hz, zero_mul]
            refine (le_antisymm ?_ zero_le).symm
            calc ∫⁻ θ in s, ℓ θ b ∂μ ≤ ∫⁻ θ, ℓ θ b ∂μ := setLIntegral_le_lintegral _ _
              _ = 0 := hz
          · have hc : 0 < Z b ∧ Z b < ∞ := ⟨pos_iff_ne_zero.2 hz, hb⟩
            simp only [hg, hc.1, hc.2, and_self, ↓reduceIte]
            rw [hdiv, ENNReal.mul_div_cancel hz hb.ne]
      _ = ∫⁻ θ in s, ∫⁻ b in t, ℓ θ b ∂ν ∂μ := lintegral_lintegral_swap hℓm'.aemeasurable
      _ = ∫⁻ θ in s, κ θ t ∂μ := by
          refine setLIntegral_congr_fun_ae hs ?_
          filter_upwards [hset] with θ h _
          exact (h t ht).symm
  have hpost := ae_eq_posterior_of_compProd_eq hcomp
  filter_upwards [hZpos, hZfin, hpost] with b h0 h1 h2
  have hb : (κ†μ) b = μ.withDensity (fun θ => ℓ θ b / Z b) := by
    rw [← h2, hη]
    congr 1
    funext θ
    simp only [hg, h0, h1, and_self, ↓reduceIte]
  refine ⟨h0, h1, hb, by rw [hb], fun j => gibbs_props _ j⟩

end BayesFormula

section Support

lemma scaledInvChiSq_pos {ν s : ℝ} (hν : 0 < ν) (hs : 0 < s) :
    ∀ᵐ x ∂(scaledInverseChiSquare ν s), 0 < x := by
  unfold scaledInverseChiSquare
  rw [ae_map_iff (by fun_prop : Measurable fun w : ℝ => ν * s / w).aemeasurable
    (measurableSet_lt measurable_const measurable_id : MeasurableSet {x : ℝ | 0 < x})]
  have h : ∀ᵐ w ∂(gammaMeasure (ν / 2) (1 / 2)), 0 < w := by
    have hm : Measurable (gammaPDF (ν / 2) (1 / 2)) := (measurable_gammaPDFReal _ _).ennreal_ofReal
    rw [gammaMeasure, ae_withDensity_iff hm]
    have hne : ∀ᵐ w ∂(volume : Measure ℝ), w ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with w hw hpdf
    rcases lt_or_gt_of_ne hw with h | h
    · exact absurd (gammaPDF_of_neg h) hpdf
    · exact h
  filter_upwards [h] with w hw using div_pos (mul_pos hν hs) hw

lemma isProb_scaledInvChiSq {ν s : ℝ} (hν : 0 < ν) :
    IsProbabilityMeasure (scaledInverseChiSquare ν s) := by
  unfold scaledInverseChiSquare
  have := isProbabilityMeasure_gammaMeasure (a := ν / 2) (r := 1 / 2) (by positivity) (by norm_num)
  infer_instance

lemma isProb_markerPrior {C : ℕ} {π γ : Fin C → ℝ} (hπ : ∀ c, 0 ≤ π c) (hπ_sum : ∑ c, π c = 1)
    (v : ℝ) : IsProbabilityMeasure (markerPrior π γ v) := by
  constructor
  rw [markerPrior, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => hπ c), hπ_sum, ENNReal.ofReal_one]

end Support

end WantedExt.Biology.SBayesRWanted

public section

namespace WantedExt.Biology.SBayesRWanted

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal
open MathlibExt.Biology.StatisticalGenetics
open MathlibExt.Probability.FiniteProbability
open Domains.Biology.StatisticalGenetics.BayesABPriors (scaledInverseChiSquare)

-- The hypotheses `hp`, `hy`, `hBhat_diag`, `hγ`, `hsβ`, `hβscale` and `hprior` belong to the model
-- and are not used by the proof.
set_option linter.unusedVariables false in
/-- **SBayesR summary-statistic likelihood and BayesR hierarchy.** For centered genotype
columns with positive squared lengths, the marginal estimates transform the working
regression `y = Xβ + ε`, `ε ~ N(0, σ²ε I)`, into a Gaussian law, for `σ²ε > 0`, with mean
`D⁻¹ᐟ² B D¹ᐟ² β` and covariance `σ²ε D⁻¹ᐟ² B D⁻¹ᐟ²`, including singular LD matrices.
The observed centered phenotype supplies the marginal estimates used in the reference
reconstruction `d̂_j = 1/(se_j² + b_j²/n_j)`. The reconstruction is a modeling approximation,
not an exact identity for arbitrary standard errors. The standardized-genotype rule
`d̂_j = n_j` is a separate reference construction.

The hierarchy hypotheses specify scaled inverse-chi-square variance marginals and,
conditional on the effect variance and fixed mixture weights `π c ≥ 0` summing to `1` with
variance multipliers `γ c ≥ 0`, independent BayesR marker effects. The first component is a
point mass at zero; the default grid is `(0, 0.01, 0.1, 1)`. The reference LD matrix `B̂` is
positive semidefinite with unit diagonal. For the exact and both reference likelihoods, for
almost every `b` under the prior predictive, the joint posterior is normalized likelihood times
prior, its effect marginal is the target `p(β | b, D, B)`, and full-conditional Gibbs updates of
markers and both variances preserve that target and retain the other coordinates.
This asserts the Gibbs target and update rule, without a convergence or mixing-rate claim.
At each state the genetic variance is the sample variance of `Xβ`, with divisor `n - 1`,
and SNP heritability is its share of genetic plus residual variance.

Positive real degrees of freedom and scales specify proper variance priors. The diagonal
reconstruction has positive denominators and marker sample sizes, as required for its
inverses. Centering is imposed on the observed phenotype, not on every realization of the
working Gaussian sampling model. The existing `ldMatrix X = XᵀX/n` is normalized explicitly;
it equals the correlation matrix directly for standardized columns.

Source: L. R. Lloyd-Jones, J. Zeng, J. Sidorenko et al., "Improved polygenic prediction by
Bayesian multiple regression on summary statistics", Nature Communications (2019), Methods,
"SBayesR model overview", Equations 1–10, and "Reference LD matrix construction",
https://doi.org/10.1038/s41467-019-12653-0. -/
theorem summary_likelihood_bayesr
    (n p C : ℕ) (hn : 0 < n) (hp : 0 < p) (hC : 0 < C)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : ∀ j, ∑ i, X i j = 0) (hD : ∀ j, 0 < (Xᵀ * X) j j)
    (y : Fin n → ℝ) (hy : ∑ i, y i = 0)
    (se : Fin p → ℝ) (ns : Fin p → ℕ) (hns : ∀ j, 0 < ns j)
    (hrec : ∀ j, 0 < se j ^ 2 + GenomicPrediction.marginalEstimate X y j ^ 2 / ns j)
    (Bhat : Matrix (Fin p) (Fin p) ℝ) (hBhat : Bhat.PosSemidef)
    (hBhat_diag : ∀ j, Bhat j j = 1)
    (π γ : Fin C → ℝ) (hπ : ∀ c, 0 ≤ π c) (hπ_sum : ∑ c, π c = 1)
    (hγ : ∀ c, 0 ≤ γ c) (hγ_zero : γ ⟨0, hC⟩ = 0)
    (νβ sβ νε sε : ℝ) (hνβ : 0 < νβ) (hsβ : 0 < sβ)
    (hνε : 0 < νε) (hsε : 0 < sε)
    (μ : Measure (State p)) [IsProbabilityMeasure μ]
    (hβscale : μ.map (fun θ => θ.2.1) = scaledInverseChiSquare νβ sβ)
    (hεscale : μ.map (fun θ => θ.2.2) = scaledInverseChiSquare νε sε)
    (hprior : ∀ᵐ v ∂μ.map (fun θ => θ.2.1),
      (μ.map (fun θ => (θ.2.1, θ.1))).condKernel v =
        Measure.pi (fun _ : Fin p => markerPrior π γ v))
    (κ : Kernel (State p) (EuclideanSpace ℝ (Fin p))) [IsMarkovKernel κ]
    (hsampling : ∀ θ, κ θ =
      (multivariateGaussian 0 ((max θ.2.2 0) • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (fun ε => toLp 2 (GenomicPrediction.marginalEstimate X (X *ᵥ θ.1 + ofLp ε)))) :
    let d := fun j => (Xᵀ * X) j j
    let S := halfDiag d
    let R := invHalfDiag d
    let B := (n : ℝ) • (R * PolygenicRiskScore.ldMatrix X * R)
    let dhat := fun j => 1 / (se j ^ 2 + GenomicPrediction.marginalEstimate X y j ^ 2 / ns j)
    B = R * (Xᵀ * X) * R ∧ B.PosSemidef ∧
    GenomicPrediction.marginalEstimate X y = (GenomicPrediction.gramDiag X)⁻¹ *ᵥ (Xᵀ *ᵥ y) ∧
    (∀ (β : Fin p → ℝ) (ε : Fin n → ℝ),
      GenomicPrediction.marginalEstimate X (X *ᵥ β + ε) =
        (R * B * S) *ᵥ β + ((GenomicPrediction.gramDiag X)⁻¹ * Xᵀ) *ᵥ ε) ∧
    (∀ θ : State p, 0 < θ.2.2 →
      κ θ = multivariateGaussian (toEuclideanLin (R * B * S) (toLp 2 θ.1))
        (θ.2.2 • (R * B * R))) ∧
    (LDScore.IsStandardized X →
      GenomicPrediction.gramDiag X = (n : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) ∧
      B = PolygenicRiskScore.ldMatrix X) ∧
    (∀ j, 0 < dhat j) ∧
    (∀ θ : State p, 0 < θ.2.2 →
      referenceLikelihood dhat Bhat θ =
        multivariateGaussian
          (toEuclideanLin (invHalfDiag dhat * Bhat * halfDiag dhat) (toLp 2 θ.1))
          (θ.2.2 • (invHalfDiag dhat * Bhat * invHalfDiag dhat)) ∧
      referenceLikelihood (fun j => (ns j : ℝ)) Bhat θ =
        multivariateGaussian
          (toEuclideanLin (invHalfDiag (fun j => (ns j : ℝ)) * Bhat *
            halfDiag (fun j => (ns j : ℝ))) (toLp 2 θ.1))
          (θ.2.2 • (invHalfDiag (fun j => (ns j : ℝ)) * Bhat *
            invHalfDiag (fun j => (ns j : ℝ))))) ∧
    (∀ v : ℝ, 0 < v →
      IsProbabilityMeasure (markerPrior π γ v) ∧
      (gaussianReal 0 (Real.toNNReal (γ ⟨0, hC⟩ * v)) = Measure.dirac 0) ∧
      iIndepFun (fun j (β : Fin p → ℝ) => β j)
        (Measure.pi (fun _ : Fin p => markerPrior π γ v)) ∧
      ∀ j : Fin p,
        (Measure.pi (fun _ : Fin p => markerPrior π γ v)).map (fun β => β j) =
          markerPrior π γ v) ∧
    (∀ (w : Fin 4 → ℝ) (v : ℝ),
      markerPrior w ![0, 1 / 100, 1 / 10, 1] v =
        ENNReal.ofReal (w 0) • Measure.dirac 0 +
        ENNReal.ofReal (w 1) • gaussianReal 0 (Real.toNNReal (v / 100)) +
        ENNReal.ofReal (w 2) • gaussianReal 0 (Real.toNNReal (v / 10)) +
        ENNReal.ofReal (w 3) • gaussianReal 0 (Real.toNNReal v)) ∧
    (∀ q ∈ [(νβ, sβ), (νε, sε)],
      IsProbabilityMeasure (scaledInverseChiSquare q.1 q.2)) ∧
    inferenceSpec μ κ ∧ inferenceSpec μ (referenceLikelihood dhat Bhat) ∧
    inferenceSpec μ (referenceLikelihood (fun j => (ns j : ℝ)) Bhat) ∧
    (∀ θ : State p, 0 < θ.2.2 →
      let vg := (θ.1 ⬝ᵥ (Xᵀ * X) *ᵥ θ.1) / ((n : ℝ) - 1)
      sampleVarUnbiased (X *ᵥ θ.1) = vg ∧
      snpHeritability X θ = vg / (vg + θ.2.2) ∧
      0 ≤ snpHeritability X θ ∧ snpHeritability X θ < 1) := by
  intro d S R B dhat
  have hd : ∀ j, 0 < d j := hD
  have hdne : ∀ j, d j ≠ 0 := fun j => (hd j).ne'
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hRS : R * S = 1 := invHalfDiag_mul_halfDiag hd
  have hRR : R * R = diagonal (fun j => (d j)⁻¹) := invHalfDiag_mul_invHalfDiag hd
  have hG : GenomicPrediction.gramDiag X = diagonal d := rfl
  have hGinv : (GenomicPrediction.gramDiag X)⁻¹ = diagonal (fun j => (d j)⁻¹) := by
    rw [hG]
    refine Matrix.inv_eq_left_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    exact inv_mul_cancel₀ (hdne j)
  have hld : PolygenicRiskScore.ldMatrix X = (n : ℝ)⁻¹ • (Xᵀ * X) := by
    ext j k
    simp only [PolygenicRiskScore.ldMatrix_apply, LDScore.ldCorr, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, transpose_apply]
    rw [div_eq_inv_mul]
  have hB1 : B = R * (Xᵀ * X) * R := by
    simp only [B, hld, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_inv_cancel₀ hnpos.ne', one_smul]
  have hBpsd : B.PosSemidef := by
    rw [hB1]
    have := (posSemidef_conjTranspose_mul_self X).conjTranspose_mul_mul_same R
    simpa [conjTranspose_eq_transpose_of_trivial, R, invHalfDiag_transpose] using this
  have hRBS : R * B * S = diagonal (fun j => (d j)⁻¹) * (Xᵀ * X) := by
    rw [hB1, ← hRR]
    simp only [Matrix.mul_assoc]
    rw [hRS, Matrix.mul_one]
  have hRBR : R * B * R =
      diagonal (fun j => (d j)⁻¹) * (Xᵀ * X) * diagonal (fun j => (d j)⁻¹) := by
    rw [hB1, ← hRR]
    simp only [Matrix.mul_assoc]
  have hmarg : ∀ v, GenomicPrediction.marginalEstimate X v =
      (GenomicPrediction.gramDiag X)⁻¹ *ᵥ (Xᵀ *ᵥ v) := by
    intro v
    funext j
    rw [hGinv, mulVec_diagonal, GenomicPrediction.marginalEstimate, div_eq_inv_mul]
  have hlin : ∀ (β : Fin p → ℝ) (ε : Fin n → ℝ),
      GenomicPrediction.marginalEstimate X (X *ᵥ β + ε) =
        (R * B * S) *ᵥ β + ((GenomicPrediction.gramDiag X)⁻¹ * Xᵀ) *ᵥ ε := by
    intro β ε
    rw [hmarg, mulVec_add, mulVec_add, hRBS, hGinv, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]
  have hsamp : ∀ θ : State p, 0 < θ.2.2 →
      κ θ = multivariateGaussian (toEuclideanLin (R * B * S) (toLp 2 θ.1))
        (θ.2.2 • (R * B * R)) := by
    intro θ hθ
    have hF : (fun ε : EuclideanSpace ℝ (Fin n) =>
        toLp 2 (GenomicPrediction.marginalEstimate X (X *ᵥ θ.1 + ofLp ε))) =
        fun ε => toLp 2 ((R * B * S) *ᵥ θ.1) +
          toLp 2 (((GenomicPrediction.gramDiag X)⁻¹ * Xᵀ) *ᵥ ofLp ε) := by
      funext ε
      rw [hlin, toLp_add]
    have h1 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (θ.2.2 • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).map
          (fun x => 0 + toLp 2 ((Real.sqrt θ.2.2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ofLp x)) := by
      rw [map_affine_stdGaussian, transpose_smul, transpose_one, smul_mul_smul_comm, Matrix.one_mul,
        Real.mul_self_sqrt hθ.le]
    rw [hsampling θ, max_eq_left hθ.le, hF, h1, Measure.map_map (by fun_prop) (by fun_prop)]
    have h2 : (fun ε : EuclideanSpace ℝ (Fin n) => toLp 2 ((R * B * S) *ᵥ θ.1) +
        toLp 2 (((GenomicPrediction.gramDiag X)⁻¹ * Xᵀ) *ᵥ ofLp ε)) ∘
        (fun x : EuclideanSpace ℝ (Fin n) =>
          (0 : EuclideanSpace ℝ (Fin n)) +
            toLp 2 ((Real.sqrt θ.2.2 • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ofLp x)) =
        fun x : EuclideanSpace ℝ (Fin n) => toLp 2 ((R * B * S) *ᵥ θ.1) +
          toLp 2 ((Real.sqrt θ.2.2 • ((GenomicPrediction.gramDiag X)⁻¹ * Xᵀ)) *ᵥ ofLp x) := by
      funext x
      simp only [Function.comp_apply, zero_add, smul_mulVec, one_mulVec, mulVec_smul]
    rw [h2, map_affine_stdGaussian]
    congr 1
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hθ.le, hRBR,
      hGinv, transpose_mul, diagonal_transpose, transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hdhat : ∀ j, 0 < dhat j := fun j => one_div_pos.2 (hrec j)
  have hns' : ∀ j, (0 : ℝ) < (ns j : ℝ) := fun j => Nat.cast_pos.2 (hns j)
  have hεpos : ∀ᵐ θ ∂μ, 0 < θ.2.2 := by
    have h := scaledInvChiSq_pos hνε hsε
    rw [← hεscale, ae_map_iff (by fun_prop : Measurable fun θ : State p => θ.2.2).aemeasurable
      (measurableSet_lt measurable_const measurable_id : MeasurableSet {x : ℝ | 0 < x})] at h
    exact h
  have href : ∀ (e : Fin p → ℝ) (θ : State p), 0 < θ.2.2 →
      referenceLikelihood e Bhat θ =
        multivariateGaussian (toEuclideanLin (invHalfDiag e * Bhat * halfDiag e) (toLp 2 θ.1))
          (θ.2.2 • (invHalfDiag e * Bhat * invHalfDiag e)) := by
    intro e θ hθ
    change multivariateGaussian _ (max θ.2.2 0 • _) = _
    rw [max_eq_left hθ.le]
  have hrefac : ∀ e : Fin p → ℝ, (∀ j, 0 < e j) →
      ∀ᵐ θ ∂μ, referenceLikelihood e Bhat θ ≪ referenceLikelihood e Bhat (0, 1, 1) := by
    intro e he
    filter_upwards [hεpos] with θ hθ
    rw [href e θ hθ, href e (0, 1, 1) one_pos]
    exact gauss_lik_ac he hBhat hθ θ.1
  have hmp : ∀ v : ℝ, IsProbabilityMeasure (markerPrior π γ v) :=
    isProb_markerPrior hπ hπ_sum
  refine ⟨hB1, hBpsd, hmarg y, hlin, hsamp, ?_, hdhat, fun θ hθ => ⟨href dhat θ hθ,
    href (fun j => (ns j : ℝ)) θ hθ⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- standardized genotypes
    intro hstd
    have hdn : ∀ j, d j = n := by
      intro j
      have h := (hstd j).2
      simp only [d, Matrix.mul_apply, transpose_apply]
      rw [← h]
      exact Finset.sum_congr rfl (fun i _ => (sq (X i j)).symm)
    refine ⟨?_, ?_⟩
    · rw [hG]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hdn]
      · simp [hij]
    · have hR : R = (Real.sqrt n)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
        simp only [R, invHalfDiag, hdn]
        rw [← diagonal_one, ← diagonal_smul]
        congr 1; funext j; simp
      simp only [B, hR, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      have hsq : (n : ℝ) * ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt hnpos.le, mul_inv_cancel₀ hnpos.ne']
      rw [hsq, one_smul]
  · -- the BayesR prior
    intro v hv
    refine ⟨hmp v, by rw [hγ_zero, zero_mul, Real.toNNReal_zero, gaussianReal_zero_var], ?_, ?_⟩
    · exact iIndepFun_pi (X := fun _ (x : ℝ) => x) (fun _ => aemeasurable_id)
    · intro j
      classical
      rw [show (fun β : Fin p → ℝ => β j) = Function.eval j from rfl, Measure.pi_map_eval]
      simp
  · -- the default grid
    intro w v
    have g0 : (![0, 1 / 100, 1 / 10, 1] : Fin 4 → ℝ) 0 = 0 := rfl
    have g1 : (![0, 1 / 100, 1 / 10, 1] : Fin 4 → ℝ) 1 = 1 / 100 := rfl
    have g2 : (![0, 1 / 100, 1 / 10, 1] : Fin 4 → ℝ) 2 = 1 / 10 := rfl
    have g3 : (![0, 1 / 100, 1 / 10, 1] : Fin 4 → ℝ) 3 = 1 := rfl
    simp only [markerPrior, Fin.sum_univ_four, g0, g1, g2, g3, zero_mul, Real.toNNReal_zero,
      gaussianReal_zero_var, one_mul]
    rw [show (1 / 100 : ℝ) * v = v / 100 by ring, show (1 / 10 : ℝ) * v = v / 10 by ring]
  · -- proper variance priors
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact isProb_scaledInvChiSq hνβ
    · exact isProb_scaledInvChiSq hνε
  · -- exact likelihood
    refine inferenceSpec_of_ac μ κ ?_
    filter_upwards [hεpos] with θ hθ
    rw [hsamp θ hθ, hsamp (0, 1, 1) one_pos]
    exact gauss_lik_ac hd hBpsd hθ θ.1
  · exact inferenceSpec_of_ac μ _ (hrefac dhat hdhat)
  · exact inferenceSpec_of_ac μ _ (hrefac _ hns')
  · -- heritability
    intro θ hθ vg
    have hmean : ∑ i, (X *ᵥ θ.1) i = 0 := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hX, zero_mul, Finset.sum_const_zero]
    have hss : ∑ i, (X *ᵥ θ.1) i ^ 2 = θ.1 ⬝ᵥ (Xᵀ * X) *ᵥ θ.1 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp only [dotProduct, sq]
    have hvar : sampleVarUnbiased (X *ᵥ θ.1) = vg := by
      simp only [sampleVarUnbiased, MathlibExt.Probability.Causality.popVar,
        MathlibExt.Probability.Causality.popMean, hmean, zero_div, sub_zero, Fintype.card_fin]
      rw [hss]
    have hvg : 0 ≤ vg := by
      refine div_nonneg ?_ (sub_nonneg.2 (Nat.one_le_cast.2 hn))
      rw [← hss]
      exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hden : 0 < vg + θ.2.2 := by linarith
    refine ⟨hvar, by rw [snpHeritability, hvar], ?_, ?_⟩
    · rw [snpHeritability, hvar]
      exact div_nonneg hvg hden.le
    · rw [snpHeritability, hvar, div_lt_one hden]
      linarith

end WantedExt.Biology.SBayesRWanted

end

