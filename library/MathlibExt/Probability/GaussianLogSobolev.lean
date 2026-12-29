/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import MathlibExt.Probability.Distributions.GaussianDensity
import MathlibExt.Probability.FunctionalInequalities.QuadraticPrekopaLeindler
import MathlibExt.MeasureTheory.Integral.PrekopaLeindler

/-!
# Gross' logarithmic Sobolev inequality for the Gaussian measure

Let `γ` be the standard Gaussian measure on a finite-dimensional real inner product space `E`.
For every smooth positive `f : E → ℝ` with `∫ f dγ = 1`,

`KL(f γ ‖ γ) = ∫ f log f dγ ≤ ½ ∫ ‖Df‖² / f dγ`

(L. Gross, 1975; M. Ledoux, ICM 2014, Theorem 2.1). Both sides are taken in `[0, ∞]`: when the
right-hand side is finite, so is the relative entropy.

The proof specializes the shared quadratic Prékopa–Leindler entropy estimate to scale one
(Bobkov and Ledoux, 2000, Proposition 3.1) (not read; unverified).

## Main results

* `klDiv_withDensity_stdGaussian_le`: Gross' inequality `KL(f γ ‖ γ) ≤ ½ ∫ ‖Df‖² / f dγ`.

## Implementation notes

The theorem keeps the full name it had in the former wanted module, so its namespace still reads
`GaussianLogSobolevWanted`. The norm of `fderiv ℝ f x` is the operator norm of the derivative,
which equals the norm of the gradient of `f` at `x`.

## References

* L. Gross, Logarithmic Sobolev inequalities, *Amer. J. Math.* 97 (1975), 1061–1083.
* M. Ledoux, Heat flows, geometric and functional inequalities, *Proceedings of the
  International Congress of Mathematicians, Seoul 2014*, Theorem 2.1.
* S. G. Bobkov and M. Ledoux, From Brunn–Minkowski to Brascamp–Lieb and to logarithmic Sobolev
  inequalities, *Geom. Funct. Anal.* 10 (2000), 1028–1052, Proposition 3.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal ContDiff

namespace MathlibExt.Probability.GaussianLogSobolevWanted

section Auxiliary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Prékopa–Leindler for the standard Gaussian measure -/

/-- **Squared norm of an affine combination.** In a real inner product space, for any real $t$,
$$(1-t)\|x\|^2 + t\|y\|^2 = \|(1-t)x+ty\|^2 + t(1-t)\|x-y\|^2.$$

Source: The real inner product expansions `norm_add_sq_real` and `norm_sub_sq_real`. -/
lemma convex_comb_norm_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (t : ℝ) (x y : F) :
    (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 =
      ‖(1 - t) • x + t • y‖ ^ 2 + t * (1 - t) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- **Interpolation identity for the standard Gaussian density.** For the standard Gaussian
density $p$ on $\mathbb R^n$, all $x,y\in\mathbb R^n$ and every real $t$,
$$p(x)^{1-t}p(y)^t = p((1-t)x+ty)\exp(-t(1-t)\|x-y\|^2/2).$$

Source: The formula for `stdGaussianPDFReal` and the squared norm of an affine combination. -/
lemma stdGaussianPDFReal_rpow_mul_rpow {n : ℕ} (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    MetaMathlibExt.stdGaussianPDFReal x ^ (1 - t) * MetaMathlibExt.stdGaussianPDFReal y ^ t =
      MetaMathlibExt.stdGaussianPDFReal ((1 - t) • x + t • y) *
        Real.exp (-(t * (1 - t) * ‖x - y‖ ^ 2 / 2)) := by
  simp only [MetaMathlibExt.stdGaussianPDFReal]
  set c : ℝ := ((√(2 * Real.pi)) ^ Fintype.card (Fin n))⁻¹
  have hc : 0 < c := by positivity
  rw [Real.mul_rpow hc.le (Real.exp_pos _).le, Real.mul_rpow hc.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  have hcc : c ^ (1 - t) * c ^ t = c := by
    rw [← Real.rpow_add hc, sub_add_cancel, Real.rpow_one]
  have key := convex_comb_norm_sq t x y
  calc c ^ (1 - t) * Real.exp (-‖x‖ ^ 2 / 2 * (1 - t)) * (c ^ t * Real.exp (-‖y‖ ^ 2 / 2 * t))
      = (c ^ (1 - t) * c ^ t) * Real.exp (-‖x‖ ^ 2 / 2 * (1 - t) + -‖y‖ ^ 2 / 2 * t) := by
        rw [Real.exp_add]; ring
    _ = c * Real.exp (-‖(1 - t) • x + t • y‖ ^ 2 / 2 + -(t * (1 - t) * ‖x - y‖ ^ 2 / 2)) := by
        rw [hcc]; congr 2; linear_combination (-1 / 2 : ℝ) * key
    _ = _ := by rw [Real.exp_add]; ring

/-- **Prékopa–Leindler inequality for the standard Gaussian on Euclidean space.** Let $\gamma$
be the standard Gaussian on $\mathbb R^n$, let $0<t<1$, and let $u,v,w$ be Borel measurable
functions with values in $[0,\infty]$. If for all $x,y$,
$$u(x)^{1-t}v(y)^t\exp(-t(1-t)\|x-y\|^2/2)\le w((1-t)x+ty),$$
then $(\int u\,d\gamma)^{1-t}(\int v\,d\gamma)^t\le \int w\,d\gamma$.

Source: The Lebesgue Prékopa–Leindler inequality (`prekopa_leindler`) applied after
multiplication by the standard Gaussian density. -/
lemma lintegral_rpow_mul_le_stdGaussian_euclidean {n : ℕ} {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) {u v w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u)
    (hv : Measurable v) (hw : Measurable w)
    (huvw : ∀ x y, u x ^ (1 - t) * v y ^ t *
      ENNReal.ofReal (Real.exp (-(t * (1 - t) * ‖x - y‖ ^ 2 / 2))) ≤ w ((1 - t) • x + t • y)) :
    (∫⁻ x, u x ∂stdGaussian _) ^ (1 - t) * (∫⁻ x, v x ∂stdGaussian _) ^ t ≤
      ∫⁻ x, w x ∂stdGaussian _ := by
  set p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (MetaMathlibExt.stdGaussianPDFReal x) with hp_def
  have hp : Measurable p := ENNReal.measurable_ofReal.comp
    MetaMathlibExt.measurable_stdGaussianPDFReal
  rw [MetaMathlibExt.stdGaussian_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hp hu,
    lintegral_withDensity_eq_lintegral_mul _ hp hv, lintegral_withDensity_eq_lintegral_mul _ hp hw]
  refine MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler ht0 ht1
    (hp.mul hu) (hp.mul hv) (hp.mul hw) fun x y => ?_
  have h1t : 0 ≤ 1 - t := by linarith
  have hpp : p x ^ (1 - t) * p y ^ t = p ((1 - t) • x + t • y) *
      ENNReal.ofReal (Real.exp (-(t * (1 - t) * ‖x - y‖ ^ 2 / 2))) := by
    simp only [hp_def]
    rw [ENNReal.ofReal_rpow_of_nonneg (MetaMathlibExt.stdGaussianPDFReal_nonneg _) h1t,
      ENNReal.ofReal_rpow_of_nonneg (MetaMathlibExt.stdGaussianPDFReal_nonneg _) ht0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (MetaMathlibExt.stdGaussianPDFReal_nonneg _) _),
      ← ENNReal.ofReal_mul (MetaMathlibExt.stdGaussianPDFReal_nonneg _),
      stdGaussianPDFReal_rpow_mul_rpow]
  change (p x * u x) ^ (1 - t) * (p y * v y) ^ t ≤ p ((1 - t) • x + t • y) * w ((1 - t) • x + t • y)
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1t, ENNReal.mul_rpow_of_nonneg _ _ ht0.le]
  calc p x ^ (1 - t) * u x ^ (1 - t) * (p y ^ t * v y ^ t)
      = (p x ^ (1 - t) * p y ^ t) * (u x ^ (1 - t) * v y ^ t) := by ring
    _ = p ((1 - t) • x + t • y) * (u x ^ (1 - t) * v y ^ t *
          ENNReal.ofReal (Real.exp (-(t * (1 - t) * ‖x - y‖ ^ 2 / 2)))) := by
        rw [hpp]; ring
    _ ≤ _ := by gcongr; exact huvw x y

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Prékopa–Leindler inequality for the standard Gaussian measure.** Let $\gamma$ be the
standard Gaussian on a finite-dimensional real inner product space, let $0<t<1$, and let $u,v,w$
be Borel measurable functions with values in $[0,\infty]$. If for all $x,y$,
$$u(x)^{1-t}v(y)^t\exp(-t(1-t)\|x-y\|^2/2)\le w((1-t)x+ty),$$
then $(\int u\,d\gamma)^{1-t}(\int v\,d\gamma)^t\le \int w\,d\gamma$.

Source: The Euclidean Gaussian Prékopa–Leindler inequality in orthonormal coordinates, using
invariance of the standard Gaussian under linear isometries (`stdGaussian_map`). -/
lemma lintegral_rpow_mul_le_stdGaussian {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {u v w : E → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (huvw : ∀ x y, u x ^ (1 - t) * v y ^ t *
      ENNReal.ofReal (Real.exp (-(t * (1 - t) * ‖x - y‖ ^ 2 / 2))) ≤ w ((1 - t) • x + t • y)) :
    (∫⁻ x, u x ∂stdGaussian E) ^ (1 - t) * (∫⁻ x, v x ∂stdGaussian E) ^ t ≤
      ∫⁻ x, w x ∂stdGaussian E := by
  let T := (stdOrthonormalBasis ℝ E).repr
  have hT : MeasurePreserving T (stdGaussian E)
      (stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    ⟨T.continuous.measurable, stdGaussian_map T⟩
  have hTs : Measurable T.symm := T.symm.continuous.measurable
  have key : ∀ g : E → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂stdGaussian E = ∫⁻ y, g (T.symm y) ∂stdGaussian _ := by
    intro g hg
    rw [← hT.lintegral_comp (f := fun y => g (T.symm y)) (hg.comp hTs)]
    simp only [LinearIsometryEquiv.symm_apply_apply]
  rw [key u hu, key v hv, key w hw]
  refine lintegral_rpow_mul_le_stdGaussian_euclidean ht0 ht1 (hu.comp hTs) (hv.comp hTs)
    (hw.comp hTs) fun x y => ?_
  have e1 : T.symm ((1 - t) • x + t • y) = (1 - t) • T.symm x + t • T.symm y := by
    rw [map_add, map_smul, map_smul]
  have e2 : ‖T.symm x - T.symm y‖ = ‖x - y‖ := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  have h := huvw (T.symm x) (T.symm y)
  rw [e2, ← e1] at h
  simpa only [Function.comp_apply] using h

/-- Gross' inequality in the form `∫ klFun f dγ ≤ ½ ∫ ‖Df‖² / f dγ` for a smooth positive `f`
with `∫ f dγ = 1`, from the compactly supported case by a cutoff and Fatou's lemma. -/
private lemma lintegral_klFun_le {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfpos : ∀ x, 0 < f x)
    (hfi : Integrable f (stdGaussian E)) (hfint : ∫ x, f x ∂stdGaussian E = 1) :
    ∫⁻ x, ENNReal.ofReal (klFun (f x)) ∂stdGaussian E ≤
      (1 / 2 : ℝ≥0∞) * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) ∂stdGaussian E := by
  have hPL : QuadraticPrekopaLeindler (stdGaussian E) 1 := by
    intro t ht ht' u v w hu hv hw huv
    exact lintegral_rpow_mul_le_stdGaussian ht ht' hu hv hw (by simpa only [mul_one] using huv)
  have h := hPL.lintegral_klFun_le zero_lt_one hf hfpos hfi
  simpa only [hfint, klFun_one, ENNReal.ofReal_zero, zero_add, ENNReal.ofReal_div_of_pos two_pos,
    ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using h

end Auxiliary

/-! ### Gross' inequality -/

/-- **Gross' logarithmic Sobolev inequality.** Let `γ` be the standard Gaussian measure on a
finite-dimensional real inner product space `E`. For every smooth (`C^∞`) positive `f` with
`∫ f dγ = 1`,
`∫ f log f dγ ≤ ½ ∫ |∇f|² / f dγ`,
where the left side is the relative entropy `KL(f γ ‖ γ)` (M. Ledoux, *Heat flows, geometric
and functional inequalities*, Proceedings of the ICM, Seoul 2014, Theorem 2.1; originally
L. Gross, Amer. J. Math. 97 (1975)). The constant does not depend on the dimension. -/
theorem klDiv_withDensity_stdGaussian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hfpos : ∀ x, 0 < f x)
    (hfint : ∫ x, f x ∂(stdGaussian E) = 1) :
    klDiv ((stdGaussian E).withDensity fun x => ENNReal.ofReal (f x)) (stdGaussian E) ≤
      (1 / 2 : ℝ≥0∞) * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ 2 / ENNReal.ofReal (f x) ∂(stdGaussian E) := by
  have hfi : Integrable f (stdGaussian E) := by
    by_contra h
    rw [integral_undef h] at hfint
    exact zero_ne_one hfint
  have hfm : Measurable f := hf.continuous.measurable
  have : IsFiniteMeasure ((stdGaussian E).withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal hfi.hasFiniteIntegral
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
  have hrn := Measure.rnDeriv_withDensity (stdGaussian E) (f := fun x => ENNReal.ofReal (f x))
    (ENNReal.measurable_ofReal.comp hfm)
  calc ∫⁻ x, ENNReal.ofReal (klFun (((stdGaussian E).withDensity fun x =>
        ENNReal.ofReal (f x)).rnDeriv (stdGaussian E) x).toReal) ∂stdGaussian E
      = ∫⁻ x, ENNReal.ofReal (klFun (f x)) ∂stdGaussian E := by
        refine lintegral_congr_ae ?_
        filter_upwards [hrn] with x hx
        rw [hx, ENNReal.toReal_ofReal (hfpos x).le]
    _ ≤ _ := lintegral_klFun_le hf hfpos hfi hfint

end MathlibExt.Probability.GaussianLogSobolevWanted
