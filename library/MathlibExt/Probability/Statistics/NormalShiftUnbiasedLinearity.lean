/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import MathlibExt.Probability.Distributions.CommonCovarianceLikelihood

/-!
# Unbiased estimation in the normal shift model forces linearity

## Main definitions

* `normalShiftLaw J h`: the law of `(Z, U)` at the shift `h` in the normal shift model, the
  product of `multivariateGaussian h J⁻¹`, the law of `Z`, with the uniform law `volume` on the
  unit interval, the law of `U`.

## Main results

* `homogeneousEstimand_eq_normalShiftMoment`: in the normal shift model with symmetric positive
  definite precision matrix `J`, a Borel measurable randomized estimator `T(Z, U)` that is
  integrable and unbiased at every shift for a positively homogeneous estimand `κdot` forces
  `κdot h = hᵀ J m` for every shift `h`, where `m = E₀[T(Z, U) Z]` exists. This is
  Proposition 1(a) of Hirano and Porter, cited in the theorem's docstring.

## Implementation notes

For positive definite `J`, the law at the shift `h` is the law at the shift `0` with density
`exp (hᵀ J z - hᵀ J h / 2)`. For every `γ > 0`, unbiasedness at `0` and at `γ h`, with
homogeneity, gives `κdot h = E₀[T (exp (γ hᵀ J Z - γ² hᵀ J h / 2) - 1) / γ]`. Dominated
convergence as `γ → 0⁺`, with a bound that is integrable because `T` is integrable at the
shifts `2 h` and `-2 h`, turns the right side into `E₀[T hᵀ J Z] = hᵀ J m`.
-/

open MeasureTheory ProbabilityTheory Filter WithLp
open MathlibExt.Probability.Distributions.CommonCovarianceLikelihood
open scoped Matrix unitInterval Topology

namespace WantedExt.Economics.PositiveHomogeneousUnbiasedEstimator

/-- The law of `(Z, U)` at the shift `h` in the normal shift model: the product of
`multivariateGaussian h J⁻¹`, the law of `Z`, with `volume` on the unit interval `I`, the uniform
law of `U`. Here `multivariateGaussian h J⁻¹` is the Gaussian law with mean `h` and covariance
`J⁻¹` when `J⁻¹` is positive semidefinite, and the point mass at `h` otherwise.

Source: [K. Hirano and J. R. Porter, *Impossibility results for nondifferentiable functionals*
(§3.2, p. 1776)][hirano2012impossibility], where `J` is the nonsingular Fisher information `J₀`;
the definition extends it to every `J` through Mathlib's conventions for `J⁻¹` and
`multivariateGaussian`. -/
@[expose] public noncomputable def normalShiftLaw {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ)
    (h : EuclideanSpace ℝ (Fin k)) : Measure (EuclideanSpace ℝ (Fin k) × I) :=
  (multivariateGaussian h J⁻¹).prod volume

private theorem commonCovarianceLogLR_zero_inv {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ)
    (hJ : J.PosDef) (v y : EuclideanSpace ℝ (Fin k)) :
    commonCovarianceLogLR v 0 J⁻¹ y = ofLp v ⬝ᵥ J *ᵥ ofLp y - ofLp v ⬝ᵥ J *ᵥ ofLp v / 2 := by
  rw [commonCovarianceLogLR, Matrix.nonsing_inv_nonsing_inv J hJ.det_pos.ne'.isUnit]
  simp

/-- For positive definite `J`, the law at the shift `v` has density `exp (vᵀ J z - vᵀ J v / 2)`
with respect to the law at the shift `0`. -/
private theorem normalShiftLaw_eq_withDensity {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ)
    (hJ : J.PosDef) (v : EuclideanSpace ℝ (Fin k)) :
    normalShiftLaw J v = (normalShiftLaw J 0).withDensity fun x =>
      ENNReal.ofReal (Real.exp (ofLp v ⬝ᵥ J *ᵥ ofLp x.1 - ofLp v ⬝ᵥ J *ᵥ ofLp v / 2)) := by
  have hrn := rnDeriv_multivariateGaussian_common_covariance_ae_reference v 0 J⁻¹ hJ.inv
  simp only [commonCovarianceLogLR_zero_inv J hJ] at hrn
  have : (multivariateGaussian v J⁻¹).HaveLebesgueDecomposition (multivariateGaussian 0 J⁻¹) :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have hd : multivariateGaussian v J⁻¹ = (multivariateGaussian 0 J⁻¹).withDensity fun y =>
      ENNReal.ofReal (Real.exp (ofLp v ⬝ᵥ J *ᵥ ofLp y - ofLp v ⬝ᵥ J *ᵥ ofLp v / 2)) := by
    rw [← withDensity_congr_ae hrn, Measure.withDensity_rnDeriv_eq _ _
      (multivariateGaussian_absolutelyContinuous_common_covariance v 0 J⁻¹ hJ.inv)]
  rw [normalShiftLaw, normalShiftLaw, hd, prod_withDensity_left (by fun_prop)]

private theorem integral_normalShiftLaw {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ) (hJ : J.PosDef)
    (T : EuclideanSpace ℝ (Fin k) × I → ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    ∫ x, T x ∂normalShiftLaw J v = ∫ x, T x *
      Real.exp (ofLp v ⬝ᵥ J *ᵥ ofLp x.1 - ofLp v ⬝ᵥ J *ᵥ ofLp v / 2) ∂normalShiftLaw J 0 := by
  rw [normalShiftLaw_eq_withDensity J hJ v, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1 with x
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm]

private theorem integrable_normalShiftLaw_iff {k : ℕ} (J : Matrix (Fin k) (Fin k) ℝ)
    (hJ : J.PosDef) (T : EuclideanSpace ℝ (Fin k) × I → ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    Integrable T (normalShiftLaw J v) ↔ Integrable (fun x => T x *
      Real.exp (ofLp v ⬝ᵥ J *ᵥ ofLp x.1 - ofLp v ⬝ᵥ J *ᵥ ofLp v / 2)) (normalShiftLaw J 0) := by
  rw [normalShiftLaw_eq_withDensity J hJ v, integrable_withDensity_iff (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _)]

private theorem abs_le_exp_add_exp_neg (t : ℝ) : |t| ≤ Real.exp t + Real.exp (-t) := by
  linarith [Real.add_one_le_exp |t|, Real.exp_abs_le t]

private theorem abs_exp_sub_one_le_abs_mul_exp_abs (u : ℝ) :
    |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp u 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Complex.norm_real, Real.norm_eq_abs] at h
  exact_mod_cast h

/-- For `B ≥ 0` and `0 < γ ≤ 1`, the difference quotient `(exp (γ A - γ² B / 2) - 1) / γ` has
absolute value at most `exp B * (exp (2 A) + exp (-2 A))`. -/
private theorem abs_exp_sub_one_div_le {γ A B : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hB : 0 ≤ B) :
    |(Real.exp (γ * A - γ ^ 2 * B / 2) - 1) / γ| ≤
      Real.exp B * (Real.exp (2 * A) + Real.exp (-(2 * A))) := by
  have h1 : γ * A ≤ γ * |A| := mul_le_mul_of_nonneg_left (le_abs_self A) hγ.le
  have h2 : γ * -|A| ≤ γ * A := mul_le_mul_of_nonneg_left (neg_abs_le A) hγ.le
  have h3 : 0 ≤ γ ^ 2 * B := by positivity
  have h4 : 0 ≤ γ * (1 - γ) * B := mul_nonneg (mul_nonneg hγ.le (by linarith)) hB
  have hu : |γ * A - γ ^ 2 * B / 2| ≤ γ * (|A| + B / 2) := by
    rw [abs_le]; constructor <;> linarith
  have hu1 : γ * (|A| + B / 2) ≤ |A| + B / 2 := mul_le_of_le_one_left (by positivity) hγ1
  have he : Real.exp |γ * A - γ ^ 2 * B / 2| ≤ Real.exp (|A| + B / 2) :=
    Real.exp_le_exp.mpr (hu.trans hu1)
  have ht : |A| + B / 2 ≤ Real.exp (|A| + B / 2) := by
    linarith [Real.add_one_le_exp (|A| + B / 2)]
  have h2A : Real.exp (2 * |A|) ≤ Real.exp (2 * A) + Real.exp (-(2 * A)) := by
    simpa [abs_mul] using Real.exp_abs_le (2 * A)
  rw [abs_div, abs_of_pos hγ, div_le_iff₀ hγ]
  calc |Real.exp (γ * A - γ ^ 2 * B / 2) - 1|
      ≤ |γ * A - γ ^ 2 * B / 2| * Real.exp |γ * A - γ ^ 2 * B / 2| :=
        abs_exp_sub_one_le_abs_mul_exp_abs _
    _ ≤ γ * (|A| + B / 2) * Real.exp (|A| + B / 2) :=
        mul_le_mul hu he (Real.exp_pos _).le (by positivity)
    _ ≤ γ * (Real.exp (|A| + B / 2) * Real.exp (|A| + B / 2)) := by
        rw [mul_assoc]; gcongr
    _ = γ * (Real.exp B * Real.exp (2 * |A|)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ γ * (Real.exp B * (Real.exp (2 * A) + Real.exp (-(2 * A)))) := by gcongr
    _ = Real.exp B * (Real.exp (2 * A) + Real.exp (-(2 * A))) * γ := by ring

/-- Let `T` and `A` be measurable and `B ≥ 0`, and let `T`, `T exp (2 A)`, `T exp (-2 A)` and,
for every `γ > 0`, `T exp (γ A - γ² B / 2)` be integrable. If `∫ T = 0` and
`∫ T exp (γ A - γ² B / 2) = γ c` for every `γ > 0`, then `c = ∫ T A`, by dominated convergence
of the difference quotients as `γ → 0⁺`. -/
private theorem eq_integral_mul_of_integral_exp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T A : α → ℝ} {B c : ℝ} (hT : Measurable T) (hA : Measurable A) (hB : 0 ≤ B)
    (h0 : Integrable T μ) (hzero : ∫ x, T x ∂μ = 0)
    (hint : ∀ γ : ℝ, 0 < γ → Integrable (fun x => T x * Real.exp (γ * A x - γ ^ 2 * B / 2)) μ)
    (hval : ∀ γ : ℝ, 0 < γ → ∫ x, T x * Real.exp (γ * A x - γ ^ 2 * B / 2) ∂μ = γ * c)
    (hpos : Integrable (fun x => T x * Real.exp (2 * A x)) μ)
    (hneg : Integrable (fun x => T x * Real.exp (-(2 * A x))) μ) :
    c = ∫ x, T x * A x ∂μ := by
  have hq : ∀ γ : ℝ, 0 < γ →
      ∫ x, T x * ((Real.exp (γ * A x - γ ^ 2 * B / 2) - 1) / γ) ∂μ = c := by
    intro γ hγ
    have hfun : (fun x => T x * ((Real.exp (γ * A x - γ ^ 2 * B / 2) - 1) / γ)) =
        fun x => (T x * Real.exp (γ * A x - γ ^ 2 * B / 2) - T x) / γ := by
      funext x; ring
    rw [hfun, integral_div, integral_sub (hint γ hγ) h0, hval γ hγ, hzero, sub_zero,
      mul_div_cancel_left₀ _ hγ.ne']
  have hderiv : ∀ a : ℝ, HasDerivAt (fun γ : ℝ => Real.exp (γ * a - γ ^ 2 * B / 2)) a 0 := by
    intro a
    have := (((hasDerivAt_id (0 : ℝ)).mul_const a).sub
      (((hasDerivAt_pow 2 (0 : ℝ)).mul_const B).div_const 2)).exp
    simpa using this
  have hlim : Tendsto (fun γ : ℝ => ∫ x, T x * ((Real.exp (γ * A x - γ ^ 2 * B / 2) - 1) / γ) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, T x * A x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => Real.exp B * (|T x * Real.exp (2 * A x)| + |T x * Real.exp (-(2 * A x))|))
      (Eventually.of_forall fun γ => by fun_prop) ?_ ((hpos.abs.add hneg.abs).const_mul _) ?_
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with γ hγ
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.exp_pos _), ← mul_add, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (abs_exp_sub_one_div_le hγ.1 hγ.2 hB) (abs_nonneg _)
    · refine ae_of_all _ fun x => ?_
      refine ((hderiv (A x)).tendsto_slope_zero_right.congr fun t => ?_).const_mul (T x)
      simp [div_eq_inv_mul]
  have hconst : Tendsto (fun γ : ℝ =>
      ∫ x, T x * ((Real.exp (γ * A x - γ ^ 2 * B / 2) - 1) / γ) ∂μ) (𝓝[>] 0) (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun γ hγ => (hq γ hγ).symm)
  exact tendsto_nhds_unique hconst hlim

/-- In the normal shift model with symmetric positive definite precision matrix `J`, a
Borel measurable randomized estimator that is integrable and unbiased at every shift for
a positively homogeneous real estimand forces that estimand to be linear. The vector
moment `m = E₀[T(Z,U) • Z]` is integrable and the estimand equals `hᵀ J m` at every shift.
Here `I` is the closed unit interval, whose volume is its uniform probability measure;
`normalShiftLaw J h` gives independent observations with Gaussian covariance `J⁻¹`.

Source: K. Hirano and J. R. Porter, "Impossibility results for nondifferentiable
functionals", *Econometrica* 80(4), 1769–1790 (2012), §3.2, Proposition 1(a), and the
Appendix, proof of Proposition 1(a). https://doi.org/10.3982/ECTA8681 -/
public theorem homogeneousEstimand_eq_normalShiftMoment {k : ℕ}
    (J : Matrix (Fin k) (Fin k) ℝ) (hJ : J.PosDef)
    (κdot : EuclideanSpace ℝ (Fin k) → ℝ)
    (T : EuclideanSpace ℝ (Fin k) × I → ℝ) (hT : Measurable T)
    (hhom : ∀ (γ : ℝ), 0 ≤ γ → ∀ h : EuclideanSpace ℝ (Fin k),
      κdot (γ • h) = γ * κdot h)
    (hInt : ∀ h : EuclideanSpace ℝ (Fin k), Integrable T (normalShiftLaw J h))
    (hUnbiased : ∀ h : EuclideanSpace ℝ (Fin k),
      (∫ x, T x ∂normalShiftLaw J h) = κdot h) :
    let m := ∫ x, T x • x.1 ∂normalShiftLaw J 0
    Integrable (fun x => T x • x.1) (normalShiftLaw J 0) ∧
      ∀ h : EuclideanSpace ℝ (Fin k), κdot h = dotProduct h (J *ᵥ m) := by
  intro m
  have hsmul : ∀ (c : ℝ) (v z : EuclideanSpace ℝ (Fin k)),
      ofLp (c • v) ⬝ᵥ J *ᵥ ofLp z = c * (ofLp v ⬝ᵥ J *ᵥ ofLp z) := fun c v z => by simp
  have hE : ∀ v : EuclideanSpace ℝ (Fin k),
      Integrable (fun x => T x * Real.exp (ofLp v ⬝ᵥ J *ᵥ ofLp x.1)) (normalShiftLaw J 0) := by
    intro v
    refine (((integrable_normalShiftLaw_iff J hJ T v).mp (hInt v)).const_mul
      (Real.exp (ofLp v ⬝ᵥ J *ᵥ ofLp v / 2))).congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [mul_left_comm, ← Real.exp_add, add_sub_cancel]
  have hM : ∀ v : EuclideanSpace ℝ (Fin k),
      Integrable (fun x => T x * (ofLp v ⬝ᵥ J *ᵥ ofLp x.1)) (normalShiftLaw J 0) := by
    intro v
    refine ((hE v).abs.add (hE (-v)).abs).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    have hneg : ofLp (-v) ⬝ᵥ J *ᵥ ofLp x.1 = -(ofLp v ⬝ᵥ J *ᵥ ofLp x.1) := by simp
    simp only [Pi.add_apply]
    rw [hneg, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _), ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le_exp_add_exp_neg _) (abs_nonneg _)
  have hJdet : IsUnit J.det := hJ.det_pos.ne'.isUnit
  have hInt1 : Integrable (fun x => T x • x.1) (normalShiftLaw J 0) := by
    have h1 : Integrable (fun x => T x • Matrix.toEuclideanCLM (𝕜 := ℝ) J x.1)
        (normalShiftLaw J 0) := by
      refine (EuclideanSpace.equiv (Fin k) ℝ).integrable_comp_iff.mp
        (integrable_pi_iff.mpr fun i => ?_)
      refine (hM (EuclideanSpace.single i 1)).congr (ae_of_all _ fun x => ?_)
      simp [Matrix.ofLp_toEuclideanCLM]
    refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) J⁻¹).integrable_comp h1).congr
      (ae_of_all _ fun x => ?_)
    simp only [map_smul]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.nonsing_inv_mul _ hJdet, map_one, one_apply_eq_self]
  refine ⟨hInt1, fun h => ?_⟩
  have hκ0 : κdot 0 = 0 := by simpa using hhom 0 le_rfl 0
  have hB : 0 ≤ ofLp h ⬝ᵥ J *ᵥ ofLp h := by
    simpa using hJ.posSemidef.dotProduct_mulVec_nonneg (ofLp h)
  have hexp : ∀ (γ : ℝ) (x : EuclideanSpace ℝ (Fin k) × I),
      ofLp (γ • h) ⬝ᵥ J *ᵥ ofLp x.1 - ofLp (γ • h) ⬝ᵥ J *ᵥ ofLp (γ • h) / 2 =
        γ * (ofLp h ⬝ᵥ J *ᵥ ofLp x.1) - γ ^ 2 * (ofLp h ⬝ᵥ J *ᵥ ofLp h) / 2 := by
    intro γ x
    simp only [WithLp.ofLp_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul]
    ring
  have key := eq_integral_mul_of_integral_exp (μ := normalShiftLaw J 0) (c := κdot h) hT
    (A := fun x => ofLp h ⬝ᵥ J *ᵥ ofLp x.1) (by fun_prop) hB (hInt 0)
    ((hUnbiased 0).trans hκ0)
    (fun γ _ => by
      simpa only [hexp] using (integrable_normalShiftLaw_iff J hJ T (γ • h)).mp (hInt (γ • h)))
    (fun γ hγ => by
      rw [← hhom γ hγ.le h, ← hUnbiased (γ • h), integral_normalShiftLaw J hJ T (γ • h)]
      simp only [hexp])
    (by simpa only [hsmul] using hE ((2 : ℝ) • h))
    (by simpa only [hsmul, neg_mul] using hE ((-2 : ℝ) • h))
  rw [key]
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
    (innerSL ℝ h).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) J)
  have hL : ∀ z, L z = ofLp h ⬝ᵥ J *ᵥ ofLp z := fun z => by
    simp [L, innerSL_apply_apply, Matrix.inner_toEuclideanCLM]
  calc ∫ x, T x * (ofLp h ⬝ᵥ J *ᵥ ofLp x.1) ∂normalShiftLaw J 0
      = ∫ x, L (T x • x.1) ∂normalShiftLaw J 0 := by
        congr 1 with x
        rw [map_smul, hL, smul_eq_mul]
    _ = L m := L.integral_comp_comm hInt1
    _ = ofLp h ⬝ᵥ J *ᵥ ofLp m := hL m

end WantedExt.Economics.PositiveHomogeneousUnbiasedEstimator
