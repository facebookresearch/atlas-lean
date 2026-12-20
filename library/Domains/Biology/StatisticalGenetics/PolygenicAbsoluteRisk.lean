/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Absolute risk under proportional hazards with competing mortality

For a fixed vector `Z` of covariates, the disease hazard at age `u` is
`I(u) = I₀(u) exp (β ⬝ᵥ Z)`. The other-cause mortality hazard `m(u, Z)` may depend on age as well
as the covariates, without being proportional to any baseline. Multiplying each hazard by the
factor `S(u) = exp (-∫ₐᵘ (I + m))` gives integrands that sum, upon integration, to `1 - S(a + s)`
for interval-integrable hazards. On a forward horizon with nonnegative, interval-integrable
hazards, these are the disease and death densities conditional on being alive and disease-free
at age `a`, with the remaining mass event-free at `a + s`. Omitting competing mortality then gives
an upper bound. At fixed competing hazard, increasing the disease relative risk increases
cumulative incidence weakly, and strictly when the relative risk increases strictly and the
integrated baseline hazard is positive. With a nonzero covariate vector and positive integrated
baseline hazard, this bounded, strictly increasing response is not proportional to the relative
risk.

At each age `a`, the marginal disease incidence averages the covariate-specific hazard against the
covariate law `F a` among people alive and disease-free at that age. The recovery formula treats
the coefficients `β` as given. If `F a` is a probability measure and the relative risk is
integrable, its mean is positive, so the marginal incidence determines `I₀(a)` by division.
There is no assumption that `F` is constant in age.

## References

* Nilanjan Chatterjee, Jianxin Shi, and Montserrat García-Closas,
  *Developing and evaluating polygenic risk prediction models for stratified disease prevention*,
  Nature Reviews Genetics 17 (2016), 392–406, Box 1 (Incidence-based model for absolute risk of
  diseases). https://doi.org/10.1038/nrg.2016.27
* M. H. Gail, L. A. Brinton, D. P. Byar, D. K. Corle, S. B. Green, C. Schairer, and J. J. Mulvihill,
  *Projecting Individualized Probabilities of Developing Breast Cancer for White Females Who Are
  Being Examined Annually*, Journal of the National Cancer Institute 81(24) (1989), 1879–1886.
  https://doi.org/10.1093/jnci/81.24.1879. Box 1 cites this paper for the competing-risk formula.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set

namespace Domains.Biology.StatisticalGenetics.PolygenicAbsoluteRisk

variable {K : ℕ}

/-- **Absolute-risk integral under proportional hazards with competing mortality.**
For coefficients `β` and a fixed vector `Z` of `K` risk factors, put $I(u)=I_0(u)\exp(\beta\cdot Z)$
and let `m u Z` be the other-cause mortality hazard. The risk from age `a` over horizon `s`,
conditional on being alive and disease-free at `a`, is
$\int_a^{a+s} I(u)\exp(-\int_a^u (I(v)+m(v,Z))\,dv)\,du$. Age `a` and horizon `s` use the same time
unit, and hazards are rates per that unit. The probability interpretation uses `a ≥ 0`, `s ≥ 0` and
nonnegative, interval-integrable hazards on the horizon. The definition itself uses oriented
interval integrals with Mathlib's usual Bochner convention (zero on nonintegrable inputs to a
Bochner integral). An empty covariate vector has dot product zero, so the disease hazard is then the
baseline itself.

Source: Chatterjee, Shi and García-Closas (2016), Box 1, absolute risk formula. -/
noncomputable def absoluteRisk (β Z : Fin K → ℝ) (I₀ : ℝ → ℝ)
    (m : ℝ → (Fin K → ℝ) → ℝ) (a s : ℝ) : ℝ :=
  let I (u : ℝ) := I₀ u * Real.exp (β ⬝ᵥ Z)
  ∫ u in a..(a + s), I u * Real.exp (-(∫ v in a..u, I v + m v Z))

variable {a s : ℝ} {β Z : Fin K → ℝ} {I₀ : ℝ → ℝ} {m : ℝ → (Fin K → ℝ) → ℝ}

/-- **Forward-horizon absolute risk as a set integral.** For `s ≥ 0`, the oriented integral in
`absoluteRisk` equals the Lebesgue integral of the same integrand over `(a, a+s]`, with no further
assumptions. The integrand represents the disease event density when the hazards are nonnegative
and interval-integrable on the horizon. -/
theorem absoluteRisk_eq_integral_Ioc (hs : 0 ≤ s) :
    absoluteRisk β Z I₀ m a s = ∫ u in Ioc a (a + s),
      (I₀ u * Real.exp (β ⬝ᵥ Z)) *
        Real.exp (-(∫ v in a..u, I₀ v * Real.exp (β ⬝ᵥ Z) + m v Z)) :=
  intervalIntegral.integral_of_le (le_add_of_nonneg_right hs)

private theorem continuousOn_eventFree {h : ℝ → ℝ} {b : ℝ} (hh : IntervalIntegrable h volume a b) :
    ContinuousOn (fun u ↦ Real.exp (-(∫ v in a..u, h v))) (uIcc a b) :=
  Real.continuous_exp.comp_continuousOn
    (hh.absolutelyContinuousOnInterval_intervalIntegral (by simp : a ∈ uIcc a b)).continuousOn.neg

private theorem integral_hazard_mul_survival {h : ℝ → ℝ} {b : ℝ}
    (hh : IntervalIntegrable h volume a b) :
    (∫ u in a..b, h u * Real.exp (-(∫ v in a..u, h v))) =
      1 - Real.exp (-(∫ v in a..b, h v)) := by
  let H (u : ℝ) := -(∫ v in a..u, h v)
  have hH : AbsolutelyContinuousOnInterval H a b :=
    (hh.absolutelyContinuousOnInterval_intervalIntegral (by simp : a ∈ uIcc a b)).neg
  have hc := isCompact_uIcc.image_of_continuousOn hH.continuousOn
  obtain ⟨l, hl⟩ := hc.bddBelow
  obtain ⟨r, hr⟩ := hc.bddAbove
  have hdiff : ContDiffOn ℝ 1 Real.exp (Icc l r) := Real.contDiff_exp.contDiffOn
  obtain ⟨L, hL⟩ := hdiff.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hS : AbsolutelyContinuousOnInterval (Real.exp ∘ H) a b :=
    hL.comp_absolutelyContinuousOnInterval
      (fun u hu ↦ ⟨hl ⟨u, hu, rfl⟩, hr ⟨u, hu, rfl⟩⟩) hH
  have hderiv : (∫ u in a..b, deriv (Real.exp ∘ H) u) =
      ∫ u in a..b, -(h u * Real.exp (H u)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hh.ae_hasDerivAt_integral] with u hu hu'
    have hd := ((hu (uIoc_subset_uIcc hu') a (by simp)).neg.exp).deriv
    simpa [H, Function.comp_def, mul_comm] using hd
  have hFTC := hS.integral_deriv_eq_sub
  rw [hderiv, intervalIntegral.integral_neg] at hFTC
  simp only [Function.comp_apply, H, intervalIntegral.integral_same, neg_zero,
    Real.exp_zero] at hFTC
  linarith

/-- **Conservation of disease, death and event-free mass.** If the baseline and competing hazards
are interval-integrable on `a..(a+s)`, the disease risk, the integral of the product of the
competing hazard and event-free survival, and the event-free survival at `a+s` sum to one.
This identity for oriented integrals does not require nonnegative hazards or a forward horizon. -/
theorem absoluteRisk_add_death_add_survival
    (hI₀ : IntervalIntegrable I₀ volume a (a + s))
    (hm : IntervalIntegrable (fun u ↦ m u Z) volume a (a + s)) :
    let I (u : ℝ) := I₀ u * Real.exp (β ⬝ᵥ Z)
    let S (u : ℝ) := Real.exp (-(∫ v in a..u, I v + m v Z))
    absoluteRisk β Z I₀ m a s + (∫ u in a..(a + s), m u Z * S u) + S (a + s) = 1 := by
  let I (u : ℝ) := I₀ u * Real.exp (β ⬝ᵥ Z)
  let S (u : ℝ) := Real.exp (-(∫ v in a..u, I v + m v Z))
  change absoluteRisk β Z I₀ m a s + (∫ u in a..(a + s), m u Z * S u) + S (a + s) = 1
  have hI : IntervalIntegrable I volume a (a + s) := hI₀.mul_const _
  have hS : ContinuousOn S (uIcc a (a + s)) := continuousOn_eventFree (hI.add hm)
  change (∫ u in a..(a + s), I u * S u) + (∫ u in a..(a + s), m u Z * S u) + S (a + s) = 1
  rw [← intervalIntegral.integral_add (hI.mul_continuousOn hS) (hm.mul_continuousOn hS)]
  simp_rw [← add_mul]
  have hsum : (∫ u in a..(a + s), (I u + m u Z) * S u) = 1 - S (a + s) :=
    integral_hazard_mul_survival (hI.add hm)
  rw [hsum, sub_add_cancel]

/-- **Range of absolute risk.** On a forward horizon with interval-integrable, nonnegative
baseline and competing hazards, disease risk belongs to `[0, 1)`. The upper bound is strict
because finite integrated total hazard leaves strictly positive event-free mass. -/
theorem absoluteRisk_mem_Ico (hs : 0 ≤ s) (hI₀ : IntervalIntegrable I₀ volume a (a + s))
    (hm : IntervalIntegrable (fun u ↦ m u Z) volume a (a + s))
    (hI₀_nonneg : ∀ u ∈ Icc a (a + s), 0 ≤ I₀ u)
    (hm_nonneg : ∀ u ∈ Icc a (a + s), 0 ≤ m u Z) :
    absoluteRisk β Z I₀ m a s ∈ Ico 0 1 := by
  let S (u : ℝ) := Real.exp (-(∫ v in a..u, I₀ v * Real.exp (β ⬝ᵥ Z) + m v Z))
  have hab := le_add_of_nonneg_right (a := a) hs
  refine ⟨?_, ?_⟩
  · rw [absoluteRisk_eq_integral_Ioc hs]
    refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
    exact mul_nonneg (mul_nonneg (hI₀_nonneg u ⟨hu.1.le, hu.2⟩) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  · have hdeath : 0 ≤ ∫ u in a..(a + s), m u Z * S u :=
      intervalIntegral.integral_nonneg hab fun u hu ↦
        mul_nonneg (hm_nonneg u hu) (Real.exp_pos _).le
    have hsurvival : 0 < S (a + s) := Real.exp_pos _
    have htotal := absoluteRisk_add_death_add_survival (β := β) hI₀ hm
    change _ + (∫ u in a..(a + s), m u Z * S u) + S (a + s) = 1 at htotal
    change absoluteRisk β Z I₀ m a s < 1
    linarith

/-- **Risk without competing mortality.** With interval-integrable baseline hazard and zero
competing hazard, absolute risk is one minus the exponential of the negative integrated disease
hazard. The identity uses the oriented interval convention even for negative horizons. -/
theorem absoluteRisk_zero_mortality (hI₀ : IntervalIntegrable I₀ volume a (a + s)) :
    absoluteRisk β Z I₀ (fun _ _ ↦ 0) a s =
      1 - Real.exp (-(∫ v in a..(a + s), I₀ v * Real.exp (β ⬝ᵥ Z))) := by
  simpa only [absoluteRisk, add_zero] using
    (integral_hazard_mul_survival (hI₀.mul_const (Real.exp (β ⬝ᵥ Z))))

/-- **Omitting competing mortality can only increase risk.** On a forward horizon with
nonnegative interval-integrable baseline and competing hazards, the absolute risk with competing
mortality is no larger than the risk obtained by setting the competing hazard to zero. -/
theorem absoluteRisk_le_zero_mortality (hs : 0 ≤ s)
    (hI₀ : IntervalIntegrable I₀ volume a (a + s))
    (hm : IntervalIntegrable (fun u ↦ m u Z) volume a (a + s))
    (hI₀_nonneg : ∀ u ∈ Icc a (a + s), 0 ≤ I₀ u)
    (hm_nonneg : ∀ u ∈ Icc a (a + s), 0 ≤ m u Z) :
    absoluteRisk β Z I₀ m a s ≤ absoluteRisk β Z I₀ (fun _ _ ↦ 0) a s := by
  let I (u : ℝ) := I₀ u * Real.exp (β ⬝ᵥ Z)
  have hI : IntervalIntegrable I volume a (a + s) := hI₀.mul_const _
  have hcont {h : ℝ → ℝ} (hh : IntervalIntegrable h volume a (a + s)) :
      ContinuousOn (fun u ↦ Real.exp (-(∫ v in a..u, h v))) (uIcc a (a + s)) :=
    continuousOn_eventFree hh
  have hab := le_add_of_nonneg_right (a := a) hs
  simp only [absoluteRisk, add_zero]
  apply intervalIntegral.integral_mono_on hab (hI.mul_continuousOn (hcont (hI.add hm)))
    (hI.mul_continuousOn (hcont hI))
  intro u hu
  have hsub : uIcc a u ⊆ uIcc a (a + s) := by
    rw [uIcc_of_le hu.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right hu.2
  have hm₀ : 0 ≤ ∫ v in a..u, m v Z := intervalIntegral.integral_nonneg hu.1
    (fun v hv ↦ hm_nonneg v (Icc_subset_Icc_right hu.2 hv))
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
    (mul_nonneg (hI₀_nonneg u hu) (Real.exp_pos _).le)
  rw [intervalIntegral.integral_add (hI.mono_set hsub) (hm.mono_set hsub)]
  exact le_add_of_nonneg_right hm₀

/-- **Relative risk increases absolute risk at fixed competing mortality.** On a forward horizon
with nonnegative interval-integrable baseline and competing hazards, increasing the log-relative
risk `β ⬝ᵥ Z` while keeping `Z` (and hence the competing hazard) fixed cannot decrease absolute
risk. The increase is strict if the log-relative risk increases strictly and the integrated
baseline hazard on the horizon is positive. -/
theorem absoluteRisk_mono_relativeRisk {β' : Fin K → ℝ} (hβ : β ⬝ᵥ Z ≤ β' ⬝ᵥ Z) (hs : 0 ≤ s)
    (hI₀ : IntervalIntegrable I₀ volume a (a + s))
    (hm : IntervalIntegrable (fun u ↦ m u Z) volume a (a + s))
    (hI₀_nonneg : ∀ u ∈ Icc a (a + s), 0 ≤ I₀ u)
    (hm_nonneg : ∀ u ∈ Icc a (a + s), 0 ≤ m u Z) :
    absoluteRisk β Z I₀ m a s ≤ absoluteRisk β' Z I₀ m a s ∧
      (β ⬝ᵥ Z < β' ⬝ᵥ Z → 0 < (∫ v in a..(a + s), I₀ v) →
        absoluteRisk β Z I₀ m a s < absoluteRisk β' Z I₀ m a s) := by
  let r (γ : Fin K → ℝ) := Real.exp (γ ⬝ᵥ Z)
  let S (γ : Fin K → ℝ) (u : ℝ) := Real.exp (-(∫ v in a..u, I₀ v * r γ + m v Z))
  have hab := le_add_of_nonneg_right (a := a) hs
  have htotal (γ : Fin K → ℝ) :
      absoluteRisk γ Z I₀ m a s + (∫ u in a..(a + s), m u Z * S γ u) + S γ (a + s) = 1 :=
    absoluteRisk_add_death_add_survival hI₀ hm
  have hcont (γ : Fin K → ℝ) : ContinuousOn (S γ) (uIcc a (a + s)) :=
    continuousOn_eventFree ((hI₀.mul_const (r γ)).add hm)
  have hcum (γ : Fin K → ℝ) (u : ℝ) (hu : u ∈ Icc a (a + s)) :
      (∫ v in a..u, I₀ v * r γ + m v Z) = (∫ v in a..u, I₀ v) * r γ + ∫ v in a..u, m v Z := by
    have hsub : uIcc a u ⊆ uIcc a (a + s) := by
      rw [uIcc_of_le hu.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right hu.2
    rw [intervalIntegral.integral_add ((hI₀.mono_set hsub).mul_const _) (hm.mono_set hsub),
      intervalIntegral.integral_mul_const]
  have hsurv (u : ℝ) (hu : u ∈ Icc a (a + s)) : S β' u ≤ S β u := by
    have h₀ : 0 ≤ ∫ v in a..u, I₀ v := intervalIntegral.integral_nonneg hu.1
      (fun v hv ↦ hI₀_nonneg v (Icc_subset_Icc_right hu.2 hv))
    dsimp only [S]
    rw [hcum β u hu, hcum β' u hu]
    exact Real.exp_le_exp.mpr (neg_le_neg (add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hβ) h₀) le_rfl))
  have hdeath := intervalIntegral.integral_mono_on hab
    (hm.mul_continuousOn (hcont β')) (hm.mul_continuousOn (hcont β))
    (fun u hu ↦ mul_le_mul_of_nonneg_left (hsurv u hu) (hm_nonneg u hu))
  have hb : a + s ∈ Icc a (a + s) := ⟨hab, le_rfl⟩
  constructor
  · linarith [htotal β, htotal β', hsurv _ hb]
  · intro hβ' h₀
    have hsurv' : S β' (a + s) < S β (a + s) := by
      dsimp only [S]
      rw [hcum β _ hb, hcum β' _ hb]
      apply Real.exp_lt_exp.mpr
      apply neg_lt_neg
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hβ') h₀) le_rfl
    linarith [htotal β, htotal β']

/-- **Absolute risk is not proportional to relative risk.** For a nonzero covariate vector `Z`,
a forward horizon with nonnegative interval-integrable baseline and competing hazards, and
positive integrated baseline hazard, no fixed factor `c` makes absolute risk equal to
`c * exp (γ ⬝ᵥ Z)` for all coefficient vectors `γ`, at fixed competing mortality. -/
theorem absoluteRisk_not_proportional_relativeRisk (hZ : Z ≠ 0) (hs : 0 ≤ s)
    (hI₀ : IntervalIntegrable I₀ volume a (a + s))
    (hm : IntervalIntegrable (fun u ↦ m u Z) volume a (a + s))
    (hI₀_nonneg : ∀ u ∈ Icc a (a + s), 0 ≤ I₀ u)
    (hm_nonneg : ∀ u ∈ Icc a (a + s), 0 ≤ m u Z)
    (hbase : 0 < ∫ v in a..(a + s), I₀ v) :
    ¬ ∃ c : ℝ, ∀ γ : Fin K → ℝ, absoluteRisk γ Z I₀ m a s = c * Real.exp (γ ⬝ᵥ Z) := by
  rintro ⟨c, hc⟩
  have hz : 0 < Z ⬝ᵥ Z := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (Z i)) ?_
    exact Ne.symm fun h ↦ hZ (dotProduct_self_eq_zero.mp h)
  have h0z : (0 : Fin K → ℝ) ⬝ᵥ Z < Z ⬝ᵥ Z := by simpa only [zero_dotProduct] using hz
  have hlt := (absoluteRisk_mono_relativeRisk h0z.le hs hI₀ hm hI₀_nonneg hm_nonneg).2 h0z hbase
  rw [hc 0, hc Z, zero_dotProduct, Real.exp_zero, mul_one] at hlt
  have hexp : 1 < Real.exp (Z ⬝ᵥ Z) := by simpa using Real.exp_lt_exp.mpr hz
  have hcpos : 0 < c := by
    refine pos_of_mul_pos_right ?_ (sub_nonneg.mpr hexp.le)
    rw [mul_comm, mul_sub, mul_one]
    exact sub_pos.mpr hlt
  let γ : Fin K → ℝ := (Real.log (1 / c) / (Z ⬝ᵥ Z)) • Z
  have hg : γ ⬝ᵥ Z = Real.log (1 / c) := by
    dsimp only [γ]
    rw [smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hz.ne']
  have h := (absoluteRisk_mem_Ico (β := γ) hs hI₀ hm hI₀_nonneg hm_nonneg).2
  have hmul : c * (1 / c) = 1 := by field_simp
  rw [hc γ, hg, Real.exp_log (by positivity), hmul] at h
  exact lt_irrefl 1 h

/-- **Mean disease hazard at age `a`.** Under a covariate measure `F a`, the integral of the
proportional disease hazard equals the age-`a` baseline times the integral of relative risk.
This is an identity of Bochner integrals; no normalization of `F a` is needed.

Source: Chatterjee, Shi and García-Closas (2016), Box 1, equation for overall incidence. -/
theorem integral_disease_hazard_eq (β : Fin K → ℝ) (I₀ : ℝ → ℝ)
    (F : ℝ → Measure (Fin K → ℝ)) (a : ℝ) :
    (∫ z, I₀ a * Real.exp (β ⬝ᵥ z) ∂(F a)) = I₀ a * ∫ z, Real.exp (β ⬝ᵥ z) ∂(F a) :=
  MeasureTheory.integral_const_mul _ _

/-- **Baseline-hazard recovery.** Given coefficients `β`, suppose the age-`a` at-risk covariate
law `F a` is a probability measure and the relative risk is integrable under `F a`. Its mean is
strictly positive. A registry incidence `Ibar` equals the mean of the covariate-specific disease
hazard under `F a` if and only if the baseline `I₀ a` equals `Ibar` divided by that mean relative
risk. No condition on `F` at other ages is required.

Source: Chatterjee, Shi and García-Closas (2016), Box 1, equation for overall incidence. -/
theorem baseline_hazard_eq_div_iff (β : Fin K → ℝ) (I₀ : ℝ → ℝ)
    (F : ℝ → Measure (Fin K → ℝ)) (a Ibar : ℝ) [IsProbabilityMeasure (F a)]
    (hRR : Integrable (fun z ↦ Real.exp (β ⬝ᵥ z)) (F a)) :
    0 < (∫ z, Real.exp (β ⬝ᵥ z) ∂(F a)) ∧
      (I₀ a = Ibar / (∫ z, Real.exp (β ⬝ᵥ z) ∂(F a)) ↔
        Ibar = ∫ z, I₀ a * Real.exp (β ⬝ᵥ z) ∂(F a)) := by
  have hpos := integral_exp_pos hRR
  exact ⟨hpos, by rw [integral_disease_hazard_eq, eq_div_iff hpos.ne', eq_comm]⟩

end Domains.Biology.StatisticalGenetics.PolygenicAbsoluteRisk
