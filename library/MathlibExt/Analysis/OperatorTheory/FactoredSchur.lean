/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Factored Schur bound for integral operators

Given $\sigma$-finite measure spaces $(X, \mu)$ and $(Y, \nu)$, Hölder conjugate exponents
$1 \le p, q \le \infty$, and a jointly measurable kernel $K : X \times Y \to \mathbb{C}$ admitting
a pointwise factorization $|K(x, y)| \le A(x, y) B(x, y)$ with jointly measurable nonnegative
factors whose row $L^q(\nu)$ and column $L^p(\mu)$ norms are essentially bounded by $C_A$ and
$C_B$, the integral operator $(Tf)(x) = \int_Y K(x, y) f(y) \, d\nu(y)$ defines a bounded
complex-linear operator $T : L^p(Y, \nu) \to L^p(X, \mu)$ with $\|T\| \le C_A C_B$.

## Main results

* `MathlibExt.Analysis.OperatorTheory.FactoredSchur.factored_schur_bound`: existence and operator
  norm bound for the integral operator induced by a factored kernel.

## Implementation notes

Replacing $f \in L^p(Y, \nu)$ by a strongly measurable representative $f_0 =ᵐ f$, we bound the
`eLpNorm` of the measurable majorant $J(x) = \int_Y A(x, y) B(x, y) \|f_0(y)\|_e \, d\nu(y)$ by
$C_A C_B \|f_0\|_{L^p(\nu)}$ in three cases:

* $p = \infty, q = 1$: `MeasureTheory.ae_ae_comm` converts the column essential bound into
  $\mu$-a.e. $x$, $\nu$-a.e. $y$, $B(x, y) \le C_B$.
* $p = 1, q = \infty$: applying the row essential bound and Tonelli's theorem
  (`lintegral_lintegral_swap`) yields the bound.
* $1 < p, q < \infty$: pointwise Hölder's inequality in $y$ followed by raising to $p$ and
  Tonelli's theorem yields the bound.

From the finite $L^p(\mu)$ bound on $J$ we deduce $\mu$-a.e. finiteness of $J(x)$ (hence
$\mu$-a.e. integrability of $y \mapsto K(x, y) f(y)$) and the `eLpNorm` bound on
$x \mapsto \int_Y K(x, y) f(y) \, d\nu(y)$, which wraps into a continuous $\mathbb{C}$-linear map
via `LinearMap.mkContinuous`.

## References

* [Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed.,
  AMS Graduate Studies in Mathematics 157 (§0.6, Lemma 0.36, (0.74)–(0.75), p. 34;
  the $\sigma$-finite setting on p. 30)][teschl2014mathematical].
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.OperatorTheory.FactoredSchur

private lemma eLpNorm_majorant_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (p q : ℝ≥0∞) [hp : Fact (1 ≤ p)] (hpq : p.HolderConjugate q)
    (A B : X → Y → ℝ≥0) (C_A C_B : ℝ≥0)
    (hA : Measurable (Function.uncurry A))
    (hB : Measurable (Function.uncurry B))
    (hrow : ∀ᵐ x ∂μ, eLpNorm (A x) q ν ≤ (C_A : ℝ≥0∞))
    (hcol : ∀ᵐ y ∂ν, eLpNorm (fun x => B x y) p μ ≤ (C_B : ℝ≥0∞))
    (f₀ : Y → ℂ) (hf₀ : Measurable f₀) :
    let J : X → ℝ≥0∞ :=
      fun x => ∫⁻ y, (A x y : ℝ≥0∞) * (B x y : ℝ≥0∞) * ‖f₀ y‖ₑ ∂ν
    eLpNorm J p μ ≤ (C_A : ℝ≥0∞) * (C_B : ℝ≥0∞) * eLpNorm f₀ p ν := by
  intro J
  have hAe : Measurable (fun z : X × Y => (A z.1 z.2 : ℝ≥0∞)) := hA.coe_nnreal_ennreal
  have hBe : Measurable (fun z : X × Y => (B z.1 z.2 : ℝ≥0∞)) := hB.coe_nnreal_ennreal
  have hfe : Measurable (fun y : Y => ‖f₀ y‖ₑ) := hf₀.eNorm
  have hJ_meas : Measurable J := by
    exact ((hAe.mul hBe).mul (hfe.comp measurable_snd)).lintegral_prod_right'
  have hAe_norm (x : X) (y : Y) : ‖A x y‖ₑ = (A x y : ℝ≥0∞) := rfl
  have hBe_norm (x : X) (y : Y) : ‖B x y‖ₑ = (B x y : ℝ≥0∞) := rfl
  by_cases hp_top : p = ⊤
  · subst hp_top
    have hq1 : q = 1 := by
      have h := hpq.inv_add_inv_eq_one
      simp only [ENNReal.inv_top, zero_add] at h
      exact ENNReal.inv_eq_one.mp h
    subst hq1
    have hB_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (B x y : ℝ≥0∞) ≤ (C_B : ℝ≥0∞) := by
      have hset : MeasurableSet {z : Y × X | (B z.2 z.1 : ℝ≥0∞) ≤ (C_B : ℝ≥0∞)} :=
        measurableSet_le (hBe.comp measurable_swap) measurable_const
      refine (Measure.ae_ae_comm hset).mp ?_
      filter_upwards [hcol] with y hy
      rw [eLpNorm_exponent_top hB.of_uncurry_right.aestronglyMeasurable] at hy
      filter_upwards [ae_le_eLpNormEssSup (f := fun x => B x y) (μ := μ)] with x hx
      exact hx.trans hy
    rw [eLpNorm_exponent_top hJ_meas.aestronglyMeasurable,
      eLpNorm_exponent_top hf₀.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hrow, hB_ae] with x hAx hBx
    rw [eNorm_eq_self]
    rw [eLpNorm_one_eq_lintegral_eNorm hA.of_uncurry_left.aestronglyMeasurable] at hAx
    simp only [hAe_norm] at hAx
    calc
      J x ≤
          ∫⁻ y, (A x y : ℝ≥0∞) * (C_B : ℝ≥0∞) * eLpNormEssSup f₀ ν ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hBx, ae_le_eLpNormEssSup (f := f₀) (μ := ν)] with y hyB hyf
        gcongr
      _ = (∫⁻ y, (A x y : ℝ≥0∞) ∂ν) *
            ((C_B : ℝ≥0∞) * eLpNormEssSup f₀ ν) := by
        simp only [mul_assoc]
        rw [lintegral_mul_const _ hA.of_uncurry_left.coe_nnreal_ennreal]
      _ ≤ (C_A : ℝ≥0∞) * ((C_B : ℝ≥0∞) * eLpNormEssSup f₀ ν) := by gcongr
      _ = (C_A : ℝ≥0∞) * (C_B : ℝ≥0∞) * eLpNormEssSup f₀ ν := by rw [mul_assoc]
  · by_cases hp_one : p = 1
    · subst hp_one
      have hq_top : q = ⊤ := by
        have h := hpq.inv_add_inv_eq_one
        simp only [inv_one] at h
        have h0 : q⁻¹ = 0 := by
          by_contra hne
          have hlt : 1 < 1 + q⁻¹ := ENNReal.lt_add_right ENNReal.one_ne_top hne
          exact hlt.ne' h
        exact ENNReal.inv_eq_zero.mp h0
      subst hq_top
      rw [eLpNorm_one_eq_lintegral_eNorm hJ_meas.aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm hf₀.aestronglyMeasurable]
      simp only [eNorm_eq_self]
      calc
        ∫⁻ x, J x ∂μ
            ≤ ∫⁻ x, ∫⁻ y,
                (C_A : ℝ≥0∞) * (B x y : ℝ≥0∞) * ‖f₀ y‖ₑ ∂ν ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hrow] with x hAx
          rw [eLpNorm_exponent_top hA.of_uncurry_left.aestronglyMeasurable] at hAx
          apply lintegral_mono_ae
          filter_upwards [ae_le_eLpNormEssSup (f := A x) (μ := ν)] with y hyA
          have hyA' : (A x y : ℝ≥0∞) ≤ (C_A : ℝ≥0∞) := hyA.trans hAx
          gcongr
        _ = ∫⁻ y, ∫⁻ x,
              (C_A : ℝ≥0∞) * (B x y : ℝ≥0∞) * ‖f₀ y‖ₑ ∂μ ∂ν := by
          exact lintegral_lintegral_swap
            (((measurable_const.mul hBe).mul (hfe.comp measurable_snd)).aemeasurable)
        _ = (C_A : ℝ≥0∞) *
              ∫⁻ y, (∫⁻ x, (B x y : ℝ≥0∞) ∂μ) * ‖f₀ y‖ₑ ∂ν := by
          rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
          congr 1; funext y
          rw [show (fun x => (C_A : ℝ≥0∞) * (B x y : ℝ≥0∞) * ‖f₀ y‖ₑ) =
              fun x => ((C_A : ℝ≥0∞) * ‖f₀ y‖ₑ) * (B x y : ℝ≥0∞) by
                funext x; ring]
          rw [lintegral_const_mul _ hB.of_uncurry_right.coe_nnreal_ennreal]
          ring
        _ ≤ (C_A : ℝ≥0∞) * ∫⁻ y, (C_B : ℝ≥0∞) * ‖f₀ y‖ₑ ∂ν := by
          refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
          filter_upwards [hcol] with y hBy
          rw [eLpNorm_one_eq_lintegral_eNorm hB.of_uncurry_right.aestronglyMeasurable] at hBy
          simp only [hBe_norm] at hBy
          exact mul_le_mul' hBy le_rfl
        _ = (C_A : ℝ≥0∞) * (C_B : ℝ≥0∞) * ∫⁻ y, ‖f₀ y‖ₑ ∂ν := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, mul_assoc]
    · have hp_gt_one : 1 < p := lt_of_le_of_ne hp.out (Ne.symm hp_one)
      have hp0 : p ≠ 0 := (zero_lt_one.trans hp_gt_one).ne'
      have hq_ne_top : q ≠ ⊤ := by
        intro hqt
        have h := hpq.inv_add_inv_eq_one
        simp only [hqt, ENNReal.inv_top, add_zero] at h
        exact hp_one (ENNReal.inv_eq_one.mp h)
      have hq0 : q ≠ 0 := by
        intro hq0'
        have h := hpq.inv_add_inv_eq_one
        simp only [hq0', ENNReal.inv_zero, add_top] at h
        exact ENNReal.top_ne_one h
      have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      have hqr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_ne_top
      have hpqr : p.toReal.HolderConjugate q.toReal := by
        refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
        · have := ENNReal.toReal_strict_mono hp_top hp_gt_one
          simpa using this
        · have h := congr_arg ENNReal.toReal hpq.inv_add_inv_eq_one
          rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0),
            ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at h
          simpa [one_div] using h
      have hpoint (x : X) :
          J x ^ p.toReal ≤
            eLpNorm (A x) q ν ^ p.toReal *
              ∫⁻ y, (B x y : ℝ≥0∞) ^ p.toReal * ‖f₀ y‖ₑ ^ p.toReal ∂ν := by
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpqr.symm
          (hA.of_uncurry_left (x := x)).coe_nnreal_ennreal.aemeasurable
          ((hB.of_uncurry_left (x := x)).coe_nnreal_ennreal.mul hfe).aemeasurable
        have hhold' : J x ≤
            (∫⁻ y, (A x y : ℝ≥0∞) ^ q.toReal ∂ν) ^ (1 / q.toReal) *
              (∫⁻ y, ((B x y : ℝ≥0∞) * ‖f₀ y‖ₑ) ^ p.toReal ∂ν) ^
                (1 / p.toReal) := by
          simpa only [J, Pi.mul_apply, mul_assoc] using hhold
        have hAx_eq : (∫⁻ y, (A x y : ℝ≥0∞) ^ q.toReal ∂ν) ^ (1 / q.toReal) =
            eLpNorm (A x) q ν := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_ne_top
            hA.of_uncurry_left.aestronglyMeasurable]
          rfl
        rw [hAx_eq] at hhold'
        have hr := ENNReal.rpow_le_rpow hhold' hpr_pos.le
        rw [ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le, one_div,
          ENNReal.rpow_inv_rpow hpr_pos.ne'] at hr
        refine hr.trans_eq ?_
        congr 1
        refine lintegral_congr fun y => ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le
      have hpow_int :
          ∫⁻ x, J x ^ p.toReal ∂μ ≤
            ((C_A : ℝ≥0∞) * (C_B : ℝ≥0∞)) ^ p.toReal *
              ∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal ∂ν := by
        calc
          ∫⁻ x, J x ^ p.toReal ∂μ
              ≤ ∫⁻ x, (C_A : ℝ≥0∞) ^ p.toReal *
                  ∫⁻ y, (B x y : ℝ≥0∞) ^ p.toReal *
                    ‖f₀ y‖ₑ ^ p.toReal ∂ν ∂μ := by
            apply lintegral_mono_ae
            filter_upwards [hrow] with x hAx
            have hAx' : eLpNorm (A x) q ν ^ p.toReal ≤ (C_A : ℝ≥0∞) ^ p.toReal :=
              ENNReal.rpow_le_rpow hAx hpr_pos.le
            exact (hpoint x).trans (by gcongr)
          _ = (C_A : ℝ≥0∞) ^ p.toReal *
                ∫⁻ x, ∫⁻ y, (B x y : ℝ≥0∞) ^ p.toReal *
                  ‖f₀ y‖ₑ ^ p.toReal ∂ν ∂μ :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpr_pos.le ENNReal.coe_ne_top)
          _ = (C_A : ℝ≥0∞) ^ p.toReal *
                ∫⁻ y, (∫⁻ x, (B x y : ℝ≥0∞) ^ p.toReal ∂μ) *
                  ‖f₀ y‖ₑ ^ p.toReal ∂ν := by
            congr 1
            rw [lintegral_lintegral_swap
              (((hBe.pow_const p.toReal).mul
                ((hfe.pow_const p.toReal).comp measurable_snd)).aemeasurable)]
            congr 1; funext y
            exact lintegral_mul_const _ (hB.of_uncurry_right.coe_nnreal_ennreal.pow_const p.toReal)
          _ ≤ (C_A : ℝ≥0∞) ^ p.toReal *
                ∫⁻ y, (C_B : ℝ≥0∞) ^ p.toReal * ‖f₀ y‖ₑ ^ p.toReal ∂ν := by
            refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
            filter_upwards [hcol] with y hBy
            have hBy' :
                ∫⁻ x, (B x y : ℝ≥0∞) ^ p.toReal ∂μ ≤
                  (C_B : ℝ≥0∞) ^ p.toReal := by
              rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
                hB.of_uncurry_right.aestronglyMeasurable] at hBy
              have := ENNReal.rpow_le_rpow hBy hpr_pos.le
              simpa only [one_div, ENNReal.rpow_inv_rpow hpr_pos.ne', hBe_norm] using this
            exact mul_le_mul' hBy' le_rfl
          _ = ((C_A : ℝ≥0∞) * (C_B : ℝ≥0∞)) ^ p.toReal *
                ∫⁻ y, ‖f₀ y‖ₑ ^ p.toReal ∂ν := by
            rw [lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hpr_pos.le ENNReal.coe_ne_top),
              ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hJ_meas.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf₀.aestronglyMeasurable]
      simp only [eNorm_eq_self]
      have hroot := ENNReal.rpow_le_rpow hpow_int (by positivity : 0 ≤ 1 / p.toReal)
      simpa only [one_div, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hpr_pos.le),
        ENNReal.rpow_rpow_inv hpr_pos.ne'] using hroot

/-- **Factored Schur bound for an integral operator.** Let $(X,\mu)$ and $(Y,\nu)$ be
$\sigma$-finite measure spaces, and let $1 \le p \le \infty$ and $1/p+1/q=1$, with
$1/\infty=0$. Let $K : X \times Y \to \mathbb{C}$ be jointly measurable, and let
$A,B : X \times Y \to [0,\infty)$ be jointly measurable factors satisfying
$|K(x,y)| \le A(x,y)B(x,y)$ for every $x,y$. Suppose finite constants
$C_A,C_B \ge 0$ satisfy $\|A(x,\cdot)\|_{L^q(\nu)} \le C_A$ for
$\mu$-almost every $x$ and $\|B(\cdot,y)\|_{L^p(\mu)} \le C_B$ for
$\nu$-almost every $y$. Then there is a bounded complex-linear operator
$T : L^p(Y,\nu) \to L^p(X,\mu)$ with $\|T\| \le C_A C_B$ such that, for every
$f \in L^p(Y,\nu)$, the integral $\int_Y K(x,y)f(y)\,d\nu(y)$ converges absolutely
for $\mu$-almost every $x$ and equals $(Tf)(x)$ there.

Source: [Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed.,
AMS Graduate Studies in Mathematics 157 (§0.6, Lemma 0.36, (0.74)–(0.75), p. 34;
the $\sigma$-finite setting on p. 30)][teschl2014mathematical]. -/
theorem factored_schur_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (p q : ℝ≥0∞) [hp : Fact (1 ≤ p)] (hpq : p.HolderConjugate q)
    (K : X → Y → ℂ) (A B : X → Y → ℝ≥0) (C_A C_B : ℝ≥0)
    (hK : Measurable (Function.uncurry K))
    (hA : Measurable (Function.uncurry A))
    (hB : Measurable (Function.uncurry B))
    (hmajorant : ∀ x y, ‖K x y‖ ≤ (A x y : ℝ) * (B x y : ℝ))
    (hrow : ∀ᵐ x ∂μ, eLpNorm (A x) q ν ≤ (C_A : ℝ≥0∞))
    (hcol : ∀ᵐ y ∂ν, eLpNorm (fun x => B x y) p μ ≤ (C_B : ℝ≥0∞)) :
    ∃ T : Lp ℂ p ν →L[ℂ] Lp ℂ p μ,
      ‖T‖ ≤ (C_A : ℝ) * (C_B : ℝ) ∧
      ∀ f : Lp ℂ p ν, ∀ᵐ x ∂μ,
        Integrable (fun y => K x y * f y) ν ∧
        (T f) x = ∫ y, K x y * f y ∂ν := by
  have hK_enorm (x : X) (y : Y) :
      ‖K x y‖ₑ ≤ (A x y : ℝ≥0∞) * (B x y : ℝ≥0∞) := by
    have h := ENNReal.ofReal_le_ofReal (hmajorant x y)
    rw [ofReal_norm, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at h
    exact h
  let I (f : Lp ℂ p ν) (x : X) : ℂ := ∫ y, K x y * f y ∂ν
  have hdata (f : Lp ℂ p ν) :
      (∀ᵐ x ∂μ, Integrable (fun y => K x y * f y) ν) ∧
      eLpNorm (I f) p μ ≤ (C_A : ℝ≥0∞) * (C_B : ℝ≥0∞) * eLpNorm f p ν := by
    let f₀ : Y → ℂ := (Lp.aestronglyMeasurable f).mk f
    have hf₀_sm : StronglyMeasurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    have hf₀_meas : Measurable f₀ := hf₀_sm.measurable
    have hf_ae : (f : Y → ℂ) =ᵐ[ν] f₀ := (Lp.aestronglyMeasurable f).ae_eq_mk
    let J : X → ℝ≥0∞ :=
      fun x => ∫⁻ y, (A x y : ℝ≥0∞) * (B x y : ℝ≥0∞) * ‖f₀ y‖ₑ ∂ν
    have hJ_meas : Measurable J :=
      ((hA.coe_nnreal_ennreal.mul hB.coe_nnreal_ennreal).mul
        (hf₀_meas.eNorm.comp measurable_snd)).lintegral_prod_right'
    have hJ_bound :
        eLpNorm J p μ ≤ (C_A : ℝ≥0∞) * (C_B : ℝ≥0∞) * eLpNorm f₀ p ν :=
      eLpNorm_majorant_le μ ν p q hpq A B C_A C_B hA hB hrow hcol f₀ hf₀_meas
    have hf_norm_eq : eLpNorm f₀ p ν = eLpNorm f p ν := eLpNorm_congr_ae hf_ae.symm
    rw [hf_norm_eq] at hJ_bound
    have hJ_lt_top : eLpNorm J p μ < ⊤ :=
      hJ_bound.trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
        (Lp.eLpNorm_lt_top f))
    have hJ_fin_ae : ∀ᵐ x ∂μ, J x < ⊤ := by
      by_cases hp_top : p = ⊤
      · subst hp_top
        rw [eLpNorm_exponent_top hJ_meas.aestronglyMeasurable] at hJ_lt_top
        filter_upwards [ae_le_eLpNormEssSup (f := J) (μ := μ)] with x hx
        exact hx.trans_lt hJ_lt_top
      · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
        have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
          hJ_meas.aestronglyMeasurable] at hJ_lt_top
        simp only [eNorm_eq_self] at hJ_lt_top
        have hlint_lt : ∫⁻ x, J x ^ p.toReal ∂μ < ⊤ := by
          have := ENNReal.rpow_lt_top_of_nonneg hpr_pos.le hJ_lt_top.ne
          simpa only [one_div, ENNReal.rpow_inv_rpow hpr_pos.ne'] using this
        filter_upwards [ae_lt_top (hJ_meas.pow_const p.toReal) hlint_lt.ne] with x hx
        by_contra htop
        push Not at htop
        have hJeq : J x = ⊤ := eq_top_iff.mpr htop
        simp [hJeq, ENNReal.top_rpow_of_pos hpr_pos] at hx
    have hle_J (x : X) : ∫⁻ y, ‖K x y * f y‖ₑ ∂ν ≤ J x := by
      calc
        ∫⁻ y, ‖K x y * f y‖ₑ ∂ν
            = ∫⁻ y, ‖K x y * f₀ y‖ₑ ∂ν := by
              refine lintegral_congr_ae ?_
              filter_upwards [hf_ae] with y hy
              rw [hy]
        _ ≤ J x := by
              refine lintegral_mono fun y => ?_
              rw [eNorm_mul]
              have hxy := hK_enorm x y
              gcongr
    have hInt : ∀ᵐ x ∂μ, Integrable (fun y => K x y * f y) ν := by
      filter_upwards [hJ_fin_ae] with x hx
      refine ⟨(hK.of_uncurry_left.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)), ?_⟩
      exact (hle_J x).trans_lt hx
    have hI_meas : AEStronglyMeasurable (I f) μ :=
      (hK.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'
    have hI_le_J : eLpNorm (I f) p μ ≤ eLpNorm J p μ := by
      refine eLpNorm_mono_eNorm_ae hI_meas (Eventually.of_forall fun x => ?_)
      rw [eNorm_eq_self]
      exact (eNorm_integral_le_lintegral_eNorm _).trans (hle_J x)
    exact ⟨hInt, hI_le_J.trans hJ_bound⟩
  have hLp (f : Lp ℂ p ν) : MemLp (I f) p μ :=
    memLp_iff.mpr ((hdata f).2.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)
      (Lp.eLpNorm_lt_top f)))
  let Tlin : Lp ℂ p ν →ₗ[ℂ] Lp ℂ p μ :=
    { toFun := fun f => (hLp f).toLp (I f)
      map_add' := by
        intro f g
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        filter_upwards [(hdata f).1, (hdata g).1] with x hfx hgx
        change I (f + g) x = I f x + I g x
        dsimp only [I]
        rw [← integral_add hfx hgx]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add f g] with y hy
        simp only [Pi.add_apply] at hy ⊢
        rw [hy, mul_add]
      map_smul' := by
        intro c f
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        refine Eventually.of_forall fun x => ?_
        change I (c • f) x = c * I f x
        dsimp only [I]
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with y hy
        simp only [Pi.smul_apply, smul_eq_mul] at hy
        rw [hy, mul_left_comm] }
  have hNorm (f : Lp ℂ p ν) : ‖Tlin f‖ ≤ ((C_A : ℝ) * (C_B : ℝ)) * ‖f‖ := by
    change ‖(hLp f).toLp (I f)‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def]
    have hfin : (C_A : ℝ≥0∞) * (C_B : ℝ≥0∞) * eLpNorm f p ν ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
        (Lp.eLpNorm_lt_top f).ne
    have hmono := ENNReal.toReal_mono hfin (hdata f).2
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using hmono
  let T : Lp ℂ p ν →L[ℂ] Lp ℂ p μ := Tlin.mkContinuous ((C_A : ℝ) * (C_B : ℝ)) hNorm
  refine ⟨T, ?_, fun f => ?_⟩
  · exact LinearMap.mkContinuous_norm_le Tlin (by positivity) hNorm
  · filter_upwards [(hdata f).1, (hLp f).coeFn_toLp] with x hInt hx
    exact ⟨hInt, hx⟩

end MathlibExt.Analysis.OperatorTheory.FactoredSchur
