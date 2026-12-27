/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosedExtr
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness

/-!
# Stationary densities of an operon under bursting or degradation noise

The slow effector level $x > 0$ of an operon is degraded at rate $\gamma$ and produced at a
regulated rate $\gamma\kappa f(x)$, where $f$ is a regulation function such as the inducible
$f(x) = (1 + x^n)/(K + x^n)$ (`inducibleRegulation`).

* **Bursting.** Production comes in bursts at rate $\gamma\kappa_b f(x)$ with exponentially
  distributed sizes of mean $b$. `IsBurstStationary f κ b u` is the stationary bursting equation.
* **Degradation noise.** The level follows
  $dx = \gamma[\kappa_d f(x) - x]\,dt + \sigma\sqrt{x}\,dw$. `degradationCurrent` is the
  probability current of its Fokker–Planck equation, and `IsReflectingStationary` asks that the
  current have derivative $0$ on $(0, \infty)$ and tend to $0$ at $0^+$.

`stationaryDensity f κ b` is $C x^{-1} e^{-x/b} \exp(\kappa \int_1^x f(y)/y\,dy)$ for $x > 0$
and $0$ for $x \le 0$, with $C$ the reciprocal of the integral of the rest over $(0, \infty)$.
Integrals of non-integrable functions and quotients by $0$ are read as $0$, so it is identically
$0$ when the rest is not integrable.

## Main results

`stationaryDensity_operon` collects the following. Here $f$ is continuous on $(0, \infty)$,
bounded below by a positive constant on $(0, 1]$ and bounded on $(0, \infty)$.

* With bursting ($\kappa_b, b > 0$), `stationaryDensity f κ_b b` is a probability density on
  $(0, \infty)$ that solves the stationary equation, and it is the only one.
* With degradation noise ($\gamma, \kappa_d > 0$, $\sigma \ne 0$), the only stationary density with
  a reflecting boundary at $0$ is `stationaryDensity f κ_e b_w`, with
  $\kappa_e = 2\gamma\kappa_d/\sigma^2$ and $b_w = \sigma^2/(2\gamma)$: the bursting density for
  $\kappa_b = \kappa_e$, $b = b_w$.
* For the inducible operon: the explicit form of the density and its interior critical points;
  and, when the tangency function has exactly two positive zeros $x_- < x_+$, the two kinds of
  bimodality delimited by the tangency values $\kappa_{b\pm}$.

## Implementation notes

Solutions are classical: $x \mapsto x\,u(x)$ is differentiable at every $x > 0$, and a density is
a function with integral $1$ over $(0, \infty)$. Powers $x^n$ are real powers. Integrals of
non-integrable functions, quotients by $0$ and derivatives at points of non-differentiability are
read as $0$.

## References

* [M. C. Mackey, M. Tyran-Kamińska and R. Yvinec, *Molecular distributions in gene regulatory
  dynamics*][mackey2010molecular]
-/

public section

namespace Domains.Biology.SystemsBiology.OperonStationaryDensity

open Real MeasureTheory Set Filter Topology

private noncomputable def logIntegral (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (1 : ℝ)..x, f y / y

private noncomputable def profile (f : ℝ → ℝ) (κ b x : ℝ) : ℝ :=
  if 0 < x then x⁻¹ * rexp (-x / b) * rexp (κ * logIntegral f x) else 0

/-- **Stationary-density formula of the noisy operon models.** For a regulation function $f$ and
real parameters $\kappa$ and $b$, let
$g(x) = x^{-1} e^{-x/b} \exp\big(\kappa \int_1^x f(y)/y \, dy\big)$ for $x > 0$ and $g(x) = 0$
for $x \le 0$. It is $u(x) = g(x) / \int_0^\infty g(y) \, dy$. An integral whose integrand is not
integrable is read as $0$, and so is a quotient by $0$; so $u$ is identically $0$ when $g$ is not
integrable over $(0, \infty)$.

Source: introduced here, for the stationary density (35) of
[M. C. Mackey, M. Tyran-Kamińska and R. Yvinec, *Molecular distributions in gene
regulatory dynamics* (§4.1, Theorem 3)][mackey2010molecular], which is stated there with a
normalizing constant $C$ and an indefinite integral, for the regulation functions of (10) and
$\kappa = \kappa_b$, $b > 0$. -/
noncomputable def stationaryDensity (f : ℝ → ℝ) (κ b x : ℝ) : ℝ :=
  profile f κ b x / ∫ y in Ioi 0, profile f κ b y

variable {f : ℝ → ℝ} {m M κ b : ℝ}

private lemma continuousOn_div_id (hf : ContinuousOn f (Ioi 0)) :
    ContinuousOn (fun y => f y / y) (Ioi 0) :=
  hf.div continuousOn_id fun _ hy => (ne_of_gt (mem_Ioi.mp hy))

private lemma intervalIntegrable_div_id (hf : ContinuousOn f (Ioi 0)) {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) : IntervalIntegrable (fun t => f t / t) volume x y :=
  ((continuousOn_div_id hf).mono fun t ht => by
    rcases le_total x y with h | h
    · rw [uIcc_of_le h] at ht; exact lt_of_lt_of_le hx ht.1
    · rw [uIcc_of_ge h] at ht; exact lt_of_lt_of_le hy ht.1).intervalIntegrable

private lemma hasDerivAt_logIntegral (hf : ContinuousOn f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logIntegral f) (f x / x) x :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_div_id hf one_pos hx)
    ((continuousOn_div_id hf).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    ((continuousOn_div_id hf).continuousAt (isOpen_Ioi.mem_nhds hx))

private lemma logIntegral_le_of_le_one (hf : ContinuousOn f (Ioi 0)) (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : logIntegral f x ≤ m * log x := by
  have hint1 : IntervalIntegrable (fun t => m * t⁻¹) volume x 1 := by
    refine (ContinuousOn.mul continuousOn_const (continuousOn_inv₀.mono ?_)).intervalIntegrable
    intro t ht
    rw [uIcc_of_le hx1] at ht
    exact ne_of_gt (lt_of_lt_of_le hx0 ht.1)
  have hmono : ∫ t in x..1, m * t⁻¹ ≤ ∫ t in x..1, f t / t := by
    refine intervalIntegral.integral_mono_on hx1 hint1 (intervalIntegrable_div_id hf hx0 one_pos) ?_
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hfm t ⟨ht0, ht.2⟩) (inv_nonneg.mpr ht0.le)
  have hcalc : ∫ t in x..1, m * t⁻¹ = -(m * log x) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx0 one_pos, one_div, log_inv]
    ring
  have hsymm : logIntegral f x = -∫ t in x..1, f t / t := by
    unfold logIntegral
    rw [intervalIntegral.integral_symm]
  rw [hsymm]
  linarith

private lemma logIntegral_le_of_one_le (hf : ContinuousOn f (Ioi 0)) (hfM : ∀ y > 0, |f y| ≤ M)
    {x : ℝ} (hx1 : 1 ≤ x) : logIntegral f x ≤ M * log x := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hint1 : IntervalIntegrable (fun t => M * t⁻¹) volume 1 x := by
    refine (ContinuousOn.mul continuousOn_const (continuousOn_inv₀.mono ?_)).intervalIntegrable
    intro t ht
    rw [uIcc_of_le hx1] at ht
    exact ne_of_gt (lt_of_lt_of_le one_pos ht.1)
  have hmono : ∫ t in (1:ℝ)..x, f t / t ≤ ∫ t in (1:ℝ)..x, M * t⁻¹ := by
    refine intervalIntegral.integral_mono_on hx1 (intervalIntegrable_div_id hf one_pos hx0) hint1 ?_
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hfM t ht0)) (inv_nonneg.mpr ht0.le)
  have hcalc : ∫ t in (1:ℝ)..x, M * t⁻¹ = M * log x := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos hx0, div_one]
  unfold logIntegral
  linarith

private lemma exp_logIntegral_le_of_le_one (hf : ContinuousOn f (Ioi 0))
    (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y)
    (hκ : 0 ≤ κ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    rexp (κ * logIntegral f x) ≤ x ^ (κ * m) := by
  rw [rpow_def_of_pos hx0]
  apply exp_le_exp.mpr
  have := logIntegral_le_of_le_one hf hfm hx0 hx1
  nlinarith [mul_le_mul_of_nonneg_left this hκ]

private lemma exp_logIntegral_le_of_one_le (hf : ContinuousOn f (Ioi 0)) (hfM : ∀ y > 0, |f y| ≤ M)
    (hκ : 0 ≤ κ) {x : ℝ} (hx1 : 1 ≤ x) :
    rexp (κ * logIntegral f x) ≤ x ^ (κ * M) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  rw [rpow_def_of_pos hx0]
  apply exp_le_exp.mpr
  have := logIntegral_le_of_one_le hf hfM hx1
  nlinarith [mul_le_mul_of_nonneg_left this hκ]

private lemma profile_of_pos {x : ℝ} (hx : 0 < x) :
    profile f κ b x = x⁻¹ * rexp (-x / b) * rexp (κ * logIntegral f x) := by
  simp [profile, hx]

private lemma profile_pos {x : ℝ} (hx : 0 < x) : 0 < profile f κ b x := by
  rw [profile_of_pos hx]; positivity

private lemma profile_nonneg (x : ℝ) : 0 ≤ profile f κ b x := by
  unfold profile; split_ifs with h
  · positivity
  · exact le_rfl

private lemma profile_le (hf : ContinuousOn f (Ioi 0)) (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y)
    (hfM : ∀ y > 0, |f y| ≤ M) (hκ : 0 ≤ κ) (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    profile f κ b x ≤ rexp (1 / b) * (x ^ (κ * m - 1) * rexp (-(1 / b) * x ^ (1 : ℝ))) +
      x ^ (κ * M - 1) * rexp (-(1 / b) * x ^ (1 : ℝ)) := by
  rw [profile_of_pos hx, rpow_one]
  have hexp : -(1 / b) * x = -x / b := by ring
  rw [hexp]
  rcases le_total x 1 with h1 | h1
  · have hE := exp_logIntegral_le_of_le_one hf hfm hκ hx h1
    have hA : x⁻¹ * rexp (-x / b) * rexp (κ * logIntegral f x) ≤
        rexp (1 / b) * (x ^ (κ * m - 1) * rexp (-x / b)) := by
      have hxm : x ^ (κ * m - 1) = x ^ (κ * m) * x⁻¹ := by
        rw [rpow_sub_one hx.ne', div_eq_mul_inv]
      have h1b : 1 ≤ rexp (1 / b) * rexp (-x / b) := by
        rw [← exp_add]; apply one_le_exp
        rw [← add_div]; apply div_nonneg _ hb.le; linarith
      have hpos : 0 ≤ x⁻¹ * x ^ (κ * m) := by positivity
      calc x⁻¹ * rexp (-x / b) * rexp (κ * logIntegral f x)
          ≤ x⁻¹ * 1 * x ^ (κ * m) := by
            gcongr
            · exact exp_le_one_iff.mpr
                (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg hx.le hb.le))
        _ = (x⁻¹ * x ^ (κ * m)) * 1 := by ring
        _ ≤ (x⁻¹ * x ^ (κ * m)) * (rexp (1 / b) * rexp (-x / b)) :=
            mul_le_mul_of_nonneg_left h1b hpos
        _ = rexp (1 / b) * (x ^ (κ * m - 1) * rexp (-x / b)) := by rw [hxm]; ring
    have hB : 0 ≤ x ^ (κ * M - 1) * rexp (-x / b) := by positivity
    linarith
  · have hE := exp_logIntegral_le_of_one_le hf hfM hκ h1
    have hxM : x ^ (κ * M - 1) = x ^ (κ * M) * x⁻¹ := by
      rw [rpow_sub_one hx.ne', div_eq_mul_inv]
    have hA : x⁻¹ * rexp (-x / b) * rexp (κ * logIntegral f x) ≤
        x ^ (κ * M - 1) * rexp (-x / b) := by
      rw [hxM]
      calc x⁻¹ * rexp (-x / b) * rexp (κ * logIntegral f x)
          ≤ x⁻¹ * rexp (-x / b) * x ^ (κ * M) := by gcongr
        _ = x ^ (κ * M) * x⁻¹ * rexp (-x / b) := by ring
    have hB : 0 ≤ rexp (1 / b) * (x ^ (κ * m - 1) * rexp (-x / b)) := by positivity
    linarith

private lemma continuousOn_profile (hf : ContinuousOn f (Ioi 0)) :
    ContinuousOn (profile f κ b) (Ioi 0) := by
  have hF : ContinuousOn (logIntegral f) (Ioi 0) := fun x hx =>
    (hasDerivAt_logIntegral hf hx).continuousAt.continuousWithinAt
  have h : ContinuousOn (fun x => x⁻¹ * rexp (-x / b) * rexp (κ * logIntegral f x)) (Ioi 0) := by
    refine ContinuousOn.mul (ContinuousOn.mul (continuousOn_inv₀.mono fun x hx => ?_) ?_) ?_
    · exact ne_of_gt (mem_Ioi.mp hx)
    · exact (continuous_exp.comp (continuous_neg.div_const b)).continuousOn
    · exact continuous_exp.comp_continuousOn (continuousOn_const.mul hF)
  exact h.congr fun x hx => profile_of_pos hx

private lemma integrableOn_profile (hf : ContinuousOn f (Ioi 0)) (hm : 0 < m)
    (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y) (hfM : ∀ y > 0, |f y| ≤ M) (hκ : 0 < κ) (hb : 0 < b) :
    IntegrableOn (profile f κ b) (Ioi 0) := by
  have hmM : m ≤ M := (hfm 1 ⟨one_pos, le_rfl⟩).trans ((le_abs_self _).trans (hfM 1 one_pos))
  have hs1 : -1 < κ * m - 1 := by nlinarith
  have hs2 : -1 < κ * M - 1 := by nlinarith
  have hg1 := integrableOn_rpow_mul_exp_neg_mul_rpow hs1 one_pos (one_div_pos.mpr hb)
  have hg2 := integrableOn_rpow_mul_exp_neg_mul_rpow hs2 one_pos (one_div_pos.mpr hb)
  have hg := (hg1.const_mul (rexp (1 / b))).add hg2
  refine hg.mono' ((continuousOn_profile hf).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (profile_nonneg x)]
  exact profile_le hf hfm hfM hκ.le hb hx

private lemma integral_profile_pos (hf : ContinuousOn f (Ioi 0)) (hm : 0 < m)
    (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y) (hfM : ∀ y > 0, |f y| ≤ M) (hκ : 0 < κ) (hb : 0 < b) :
    0 < ∫ y in Ioi 0, profile f κ b y := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall profile_nonneg)
    (integrableOn_profile hf hm hfm hfM hκ hb)]
  have : Function.support (profile f κ b) ∩ Ioi 0 = Ioi 0 := by
    ext x
    simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨(profile_pos h).ne', h⟩⟩
  rw [this, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

private lemma hasDerivAt_exp_logIntegral (hf : ContinuousOn f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => rexp (κ * logIntegral f y))
      (rexp (κ * logIntegral f x) * (κ * (f x / x))) x :=
  ((hasDerivAt_logIntegral hf hx).const_mul κ).exp

private lemma tendsto_exp_logIntegral_zero (hf : ContinuousOn f (Ioi 0)) (hm : 0 < m)
    (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y) (hκ : 0 < κ) :
    Tendsto (fun x => rexp (κ * logIntegral f x)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => x ^ (κ * m)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => x ^ (κ * m)) 0 :=
      continuousAt_rpow_const 0 _ (Or.inr (by positivity))
    have := hc.tendsto
    rw [zero_rpow (by positivity : κ * m ≠ 0)] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun x => (exp_pos _).le) ?_ h0
  filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
  exact exp_logIntegral_le_of_le_one hf hfm hκ.le hx.1 hx.2.le

private lemma inv_mul_exp_logIntegral_le (hf : ContinuousOn f (Ioi 0))
    (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y)
    (hfM : ∀ y > 0, |f y| ≤ M) (hκ : 0 ≤ κ) {x : ℝ} (hx : 0 < x) :
    x⁻¹ * rexp (κ * logIntegral f x) ≤ x ^ (κ * m - 1) + x ^ (κ * M - 1) := by
  rw [rpow_sub_one hx.ne', rpow_sub_one hx.ne']
  rcases le_total x 1 with h1 | h1
  · have := exp_logIntegral_le_of_le_one hf hfm hκ hx h1
    have h2 : 0 ≤ x ^ (κ * M) / x := by positivity
    have h3 : x⁻¹ * rexp (κ * logIntegral f x) ≤ x ^ (κ * m) / x := by
      rw [div_eq_inv_mul]; gcongr
    linarith
  · have := exp_logIntegral_le_of_one_le hf hfM hκ h1
    have h2 : 0 ≤ x ^ (κ * m) / x := by positivity
    have h3 : x⁻¹ * rexp (κ * logIntegral f x) ≤ x ^ (κ * M) / x := by
      rw [div_eq_inv_mul]; gcongr
    linarith

private lemma continuousOn_exp_logIntegral (hf : ContinuousOn f (Ioi 0)) :
    ContinuousOn (fun y => rexp (κ * logIntegral f y)) (Ioi 0) := fun _ hy =>
  (hasDerivAt_exp_logIntegral (κ := κ) hf hy).continuousAt.continuousWithinAt

private lemma intervalIntegrable_deriv_exp_logIntegral (hf : ContinuousOn f (Ioi 0)) (hm : 0 < m)
    (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y) (hfM : ∀ y > 0, |f y| ≤ M) (hκ : 0 < κ) {x : ℝ}
    (hx : 0 < x) :
    IntervalIntegrable (fun y => rexp (κ * logIntegral f y) * (κ * (f y / y))) volume 0 x := by
  have hmM : m ≤ M := (hfm 1 ⟨one_pos, le_rfl⟩).trans ((le_abs_self _).trans (hfM 1 one_pos))
  have hs1 : -1 < κ * m - 1 := by nlinarith
  have hs2 : -1 < κ * M - 1 := by nlinarith
  have hg : IntervalIntegrable (fun y => κ * M * (y ^ (κ * m - 1) + y ^ (κ * M - 1))) volume 0 x :=
    ((intervalIntegral.intervalIntegrable_rpow' hs1).add
      (intervalIntegral.intervalIntegrable_rpow' hs2)).const_mul (κ * M)
  refine hg.mono_fun' ?_ ?_
  · rw [uIoc_of_le hx.le]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ((continuousOn_exp_logIntegral hf).mul
      (continuousOn_const.mul (continuousOn_div_id hf))).mono fun y hy => hy.1
  · rw [uIoc_of_le hx.le]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun y hy => ?_)
    have hy0 : 0 < y := hy.1
    have hb := inv_mul_exp_logIntegral_le hf hfm hfM hκ.le hy0
    have hfy := hfM y hy0
    have hM0 : 0 ≤ κ * M := by nlinarith
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_mul, abs_of_pos hκ, abs_div,
      abs_of_pos hy0]
    calc rexp (κ * logIntegral f y) * (κ * (|f y| / y))
        = κ * |f y| * (y⁻¹ * rexp (κ * logIntegral f y)) := by ring
      _ ≤ κ * M * (y ^ (κ * m - 1) + y ^ (κ * M - 1)) := by gcongr

private lemma integral_deriv_exp_logIntegral (hf : ContinuousOn f (Ioi 0)) (hm : 0 < m)
    (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y) (hfM : ∀ y > 0, |f y| ≤ M) (hκ : 0 < κ) {x : ℝ}
    (hx : 0 < x) :
    ∫ y in (0:ℝ)..x, rexp (κ * logIntegral f y) * (κ * (f y / y)) =
      rexp (κ * logIntegral f x) := by
  set G : ℝ → ℝ := fun y => if 0 < y then rexp (κ * logIntegral f y) else 0 with hG
  have hGpos : ∀ y, 0 < y → G y = rexp (κ * logIntegral f y) := fun y hy => by simp [hG, hy]
  have hGcont : ContinuousOn G (Icc 0 x) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with h | h
    · subst h
      have hz : ContinuousWithinAt G (Ioi 0) 0 := by
        have h1 := tendsto_exp_logIntegral_zero hf hm hfm hκ
        have h2 : G 0 = 0 := by simp [hG]
        rw [ContinuousWithinAt, h2]
        exact h1.congr' (eventually_nhdsWithin_of_forall fun z hz => (hGpos z hz).symm)
      exact (continuousWithinAt_Ioi_iff_Ici.mp hz).mono fun z hz => hz.1
    · have hEq : G =ᶠ[𝓝 y] fun z => rexp (κ * logIntegral f z) :=
        eventually_of_mem (Ioi_mem_nhds h) fun z hz => hGpos z hz
      exact ((hasDerivAt_exp_logIntegral (κ := κ) hf h).continuousAt.congr
        hEq.symm).continuousWithinAt
  have hGderiv : ∀ y ∈ Ioo 0 x, HasDerivAt G (rexp (κ * logIntegral f y) * (κ * (f y / y))) y := by
    intro y hy
    have hEq : G =ᶠ[𝓝 y] fun z => rexp (κ * logIntegral f z) :=
      eventually_of_mem (Ioi_mem_nhds hy.1) fun z hz => hGpos z hz
    exact (hasDerivAt_exp_logIntegral hf hy.1).congr_of_eventuallyEq hEq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hGcont hGderiv
    (intervalIntegrable_deriv_exp_logIntegral hf hm hfm hfM hκ hx), hGpos x hx]
  simp [hG]

/-- **Stationary equation of the bursting operon model.** For a regulation function $f$, a
frequency parameter $\kappa$ and a mean burst size $b$, a function $u$ solves the stationary
bursting equation if, at every $x > 0$, the function $y \mapsto y\,u(y)$ has derivative
$\kappa f(x) u(x) - \kappa \int_0^x f(y) u(y)\, b^{-1} e^{-(x-y)/b} \, dy$. An integral whose
integrand is not integrable is read as $0$, and so is a quotient by $0$: for $b = 0$ the kernel
$b^{-1} e^{-(x-y)/b}$ is $0$ and the integral term vanishes.

Source: introduced here, for the stationary equation (34) of
[M. C. Mackey, M. Tyran-Kamińska and R. Yvinec, *Molecular distributions in gene regulatory
dynamics* (§4.1, (33) and (34), with the burst-size density (30))][mackey2010molecular], which is
written there for the regulation functions of (10) and exponential burst sizes of mean $b$; the
classical solution notion is chosen here. -/
def IsBurstStationary (f : ℝ → ℝ) (κ b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ x > 0, HasDerivAt (fun y => y * u y)
    (κ * f x * u x - κ * ∫ y in (0:ℝ)..x, f y * u y * (b⁻¹ * rexp (-(x - y) / b))) x

private lemma stationaryDensity_of_pos' {x : ℝ} (hx : 0 < x) :
    stationaryDensity f κ b x =
      x⁻¹ * rexp (-x / b) * rexp (κ * logIntegral f x) / ∫ y in Ioi 0, profile f κ b y := by
  rw [stationaryDensity, profile_of_pos hx]

private theorem isBurstStationary_stationaryDensity (hf : ContinuousOn f (Ioi 0)) (hm : 0 < m)
    (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y) (hfM : ∀ y > 0, |f y| ≤ M) (hκ : 0 < κ) (hb : 0 < b) :
    IsBurstStationary f κ b (stationaryDensity f κ b) := by
  intro x hx
  set Z := ∫ y in Ioi 0, profile f κ b y with hZ
  have hZpos : 0 < Z := integral_profile_pos hf hm hfm hfM hκ hb
  -- the function y * u y near x
  have hEq : (fun y => y * stationaryDensity f κ b y) =ᶠ[𝓝 x]
      fun y => rexp (-y / b) * rexp (κ * logIntegral f y) / Z := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [stationaryDensity_of_pos' hy, ← hZ]
    have hy0 : (y : ℝ) ≠ 0 := ne_of_gt hy
    field_simp
  have hd : HasDerivAt (fun y => rexp (-y / b) * rexp (κ * logIntegral f y) / Z)
      ((rexp (-x / b) * (-1 / b) * rexp (κ * logIntegral f x) +
        rexp (-x / b) * (rexp (κ * logIntegral f x) * (κ * (f x / x)))) / Z) x := by
    have h1 : HasDerivAt (fun y => rexp (-y / b)) (rexp (-x / b) * (-1 / b)) x := by
      have : HasDerivAt (fun y : ℝ => -y / b) (-1 / b) x := by
        simpa using ((hasDerivAt_id x).neg.div_const b)
      exact this.exp
    exact (h1.mul (hasDerivAt_exp_logIntegral hf hx)).div_const Z
  refine (hd.congr_of_eventuallyEq hEq).congr_deriv ?_
  -- compute the convolution integral
  have hconv : ∫ y in (0:ℝ)..x, f y * stationaryDensity f κ b y * (b⁻¹ * rexp (-(x - y) / b)) =
      (b⁻¹ * rexp (-x / b) / (κ * Z)) *
        ∫ y in (0:ℝ)..x, rexp (κ * logIntegral f y) * (κ * (f y / y)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.le] at hy
    rcases eq_or_lt_of_le hy.1 with h | h
    · subst h
      simp [stationaryDensity, profile]
    · rw [stationaryDensity_of_pos' h, ← hZ]
      have hexp : rexp (-y / b) * rexp (-(x - y) / b) = rexp (-x / b) := by
        rw [← exp_add]; congr 1; ring
      have hy0 : y ≠ 0 := ne_of_gt h
      have hκ0 : κ ≠ 0 := ne_of_gt hκ
      have hZ0 : Z ≠ 0 := ne_of_gt hZpos
      rw [← hexp]
      field_simp
  rw [hconv, integral_deriv_exp_logIntegral hf hm hfm hfM hκ hx, stationaryDensity_of_pos' hx, ← hZ]
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  have hZ0 : Z ≠ 0 := ne_of_gt hZpos
  have hb0 : b ≠ 0 := ne_of_gt hb
  field_simp
  ring

private lemma stationaryDensity_nonneg (x : ℝ) : 0 ≤ stationaryDensity f κ b x :=
  div_nonneg (profile_nonneg x) (setIntegral_nonneg measurableSet_Ioi fun y _ => profile_nonneg y)

private lemma integrableOn_stationaryDensity (hf : ContinuousOn f (Ioi 0)) (hm : 0 < m)
    (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y) (hfM : ∀ y > 0, |f y| ≤ M) (hκ : 0 < κ) (hb : 0 < b) :
    IntegrableOn (stationaryDensity f κ b) (Ioi 0) :=
  (integrableOn_profile hf hm hfm hfM hκ hb).div_const _

private lemma integral_stationaryDensity (hf : ContinuousOn f (Ioi 0)) (hm : 0 < m)
    (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y) (hfM : ∀ y > 0, |f y| ≤ M) (hκ : 0 < κ) (hb : 0 < b) :
    ∫ x in Ioi 0, stationaryDensity f κ b x = 1 := by
  unfold stationaryDensity
  rw [integral_div]
  exact div_self (integral_profile_pos hf hm hfm hfM hκ hb).ne'

private theorem eqOn_stationaryDensity_of_isBurstStationary (hf : ContinuousOn f (Ioi 0))
    (hm : 0 < m)
    (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y) (hfM : ∀ y > 0, |f y| ≤ M) (hκ : 0 < κ) (hb : 0 < b)
    {u : ℝ → ℝ} (hu : IntegrableOn u (Ioi 0)) (hu1 : ∫ x in Ioi 0, u x = 1)
    (hst : IsBurstStationary f κ b u) : EqOn u (stationaryDensity f κ b) (Ioi 0) := by
  have hmM : m ≤ M := (hfm 1 ⟨one_pos, le_rfl⟩).trans ((le_abs_self _).trans (hfM 1 one_pos))
  have hM0 : 0 ≤ M := hm.le.trans hmM
  -- `u` is continuous on `(0, ∞)`
  have hucont : ∀ x > 0, ContinuousAt u x := by
    intro x hx
    have h1 : ContinuousAt (fun y => y * u y) x := (hst x hx).continuousAt
    have h2 : ContinuousAt (fun y => (y * u y) / y) x := h1.div continuousAt_id (ne_of_gt hx)
    refine h2.congr ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    field_simp [(mem_Ioi.mp hy).ne']
  set g : ℝ → ℝ := fun z => f z * u z * rexp (z / b) with hg
  have hgcont : ContinuousOn g (Ioi 0) := by
    refine (hf.mul fun z hz => (hucont z hz).continuousWithinAt).mul ?_
    exact (continuous_exp.comp (continuous_id.div_const b)).continuousOn
  have hgint : ∀ x > 0, IntervalIntegrable g volume 0 x := by
    intro x hx
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    have hbd : IntegrableOn (fun z => M * rexp (x / b) * ‖u z‖) (Ioc 0 x) :=
      ((hu.mono_set Ioc_subset_Ioi_self).norm).const_mul _
    refine hbd.mono' ((hgcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun z hz => ?_)
    simp only [hg, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have h1 : |f z| ≤ M := hfM z hz.1
    have h2 : rexp (z / b) ≤ rexp (x / b) := exp_le_exp.mpr (div_le_div_of_nonneg_right hz.2 hb.le)
    calc |f z| * |u z| * rexp (z / b) ≤ M * |u z| * rexp (x / b) := by gcongr
      _ = M * rexp (x / b) * |u z| := by ring
  set W : ℝ → ℝ := fun x => ∫ z in (0:ℝ)..x, g z with hW
  have hWd : ∀ x > 0, HasDerivAt W (g x) x := fun x hx =>
    intervalIntegral.integral_hasDerivAt_right (hgint x hx)
      (hgcont.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hgcont.continuousAt (Ioi_mem_nhds hx))
  have hconv : ∀ x > 0, ∫ y in (0:ℝ)..x, f y * u y * (b⁻¹ * rexp (-(x - y) / b)) =
      b⁻¹ * rexp (-x / b) * W x := by
    intro x hx
    rw [hW, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [hg]
    have : rexp (-(x - y) / b) = rexp (-x / b) * rexp (y / b) := by
      rw [← exp_add]; congr 1; ring
    rw [this]; ring
  have hexpd : ∀ x : ℝ, HasDerivAt (fun y => rexp (-y / b)) (rexp (-x / b) * (-1 / b)) x := by
    intro x
    have : HasDerivAt (fun y : ℝ => -y / b) (-1 / b) x := by
      simpa using ((hasDerivAt_id x).neg.div_const b)
    exact this.exp
  set φ : ℝ → ℝ := fun x => x * u x - κ * (rexp (-x / b) * W x) with hφdef
  have hφ : ∀ x > 0, HasDerivAt φ 0 x := by
    intro x hx
    have h1 := hst x hx
    rw [hconv x hx] at h1
    have h3 := h1.sub (((hexpd x).mul (hWd x hx)).const_mul κ)
    convert h3 using 1
    simp only [hg]
    have hee : rexp (-x / b) * rexp (x / b) = 1 := by
      rw [← exp_add, show -x / b + x / b = 0 by ring, exp_zero]
    linear_combination (κ * f x * u x) * hee
  have hφc : ∀ x > 0, φ x = φ 1 := fun x hx =>
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
      (fun y (hy : y ∈ Ioi (0:ℝ)) => (hφ y hy).differentiableAt.differentiableWithinAt)
      (fun y (hy : y ∈ Ioi (0:ℝ)) => (hφ y hy).deriv) (mem_Ioi.mpr hx) (mem_Ioi.mpr one_pos)
  have hWlim : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' (hgint 1 one_pos)
      (left_mem_uIcc (a := (0:ℝ)) (b := 1))
    have h0 : W 0 = 0 := by simp [hW]
    have hcw : ContinuousWithinAt W (uIcc 0 1) 0 := hc 0 left_mem_uIcc
    rw [ContinuousWithinAt, h0] at hcw
    have hle : 𝓝[>] (0:ℝ) ≤ 𝓝[uIcc 0 1] 0 := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT one_pos]
      exact nhdsWithin_mono _ (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self)
    exact hcw.mono_left hle
  have hlim : Tendsto (fun x => x * u x) (𝓝[>] 0) (𝓝 (φ 1)) := by
    have hexpc : Tendsto (fun x : ℝ => rexp (-x / b)) (𝓝[>] 0) (𝓝 1) := by
      have hcont : Continuous (fun x : ℝ => rexp (-x / b)) := by fun_prop
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have := tendsto_const_nhds (x := φ 1) |>.add ((hexpc.mul hWlim).const_mul κ)
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have := hφc x hx
    simp only [hφdef] at this ⊢
    linarith
  have hc0 : φ 1 = 0 := by
    by_contra hc
    have hcpos : 0 < |φ 1| := abs_pos.mpr hc
    have hev : ∀ᶠ x in 𝓝[>] 0, |φ 1| / 2 < |x * u x| :=
      (hlim.abs).eventually (lt_mem_nhds (half_lt_self hcpos))
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    have hint : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 δ) := by
      have hbd : IntegrableOn (fun x => (2 / |φ 1|) * ‖u x‖) (Ioo 0 δ) :=
        ((hu.mono_set Ioo_subset_Ioi_self).norm).const_mul _
      refine hbd.mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        exact fun x hx => (continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx.1))).continuousWithinAt
      · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx => ?_)
        have hx0 : 0 < x := hx.1
        have h1 := hsub hx
        simp only [mem_ofPred_eq] at h1
        rw [abs_mul, abs_of_pos hx0] at h1
        rw [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hx0 _), rpow_neg_one, Real.norm_eq_abs]
        rw [inv_le_iff_one_le_mul₀ hx0]
        have : |φ 1| / 2 ≤ x * |u x| := h1.le
        calc (1:ℝ) = (2 / |φ 1|) * (|φ 1| / 2) := by field_simp
          _ ≤ (2 / |φ 1|) * (x * |u x|) := by gcongr
          _ = 2 / |φ 1| * |u x| * x := by ring
    exact absurd ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mp hint) (lt_irrefl _)
  have hxu : ∀ x > 0, x * u x = κ * (rexp (-x / b) * W x) := by
    intro x hx
    have := hφc x hx
    simp only [hφdef] at this
    linarith
  have hux : ∀ x > 0, u x = κ * (rexp (-x / b) * W x) / x := by
    intro x hx
    rw [← hxu x hx]
    field_simp [ne_of_gt hx]
  have hWode : ∀ x > 0, HasDerivAt W ((κ * (f x / x)) * W x) x := by
    intro x hx
    convert hWd x hx using 1
    simp only [hg]
    rw [hux x hx]
    have hee : rexp (-x / b) * rexp (x / b) = 1 := by
      rw [← exp_add, show -x / b + x / b = 0 by ring, exp_zero]
    rw [show f x * (κ * (rexp (-x / b) * W x) / x) * rexp (x / b) =
      κ * (f x / x) * W x * (rexp (-x / b) * rexp (x / b)) by ring, hee, mul_one]
  have hEode : ∀ x > 0, HasDerivAt (fun y => rexp (κ * logIntegral f y))
      ((κ * (f x / x)) * rexp (κ * logIntegral f x)) x := fun x hx => by
    have := hasDerivAt_exp_logIntegral (κ := κ) hf hx
    convert this using 1
    ring
  have hWE : ∀ x > 0,
      W x = W 1 / rexp (κ * logIntegral f 1) * rexp (κ * logIntegral f x) := by
    have h0 := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Ioi
      (g := fun x => κ * (f x / x)) (continuousOn_const.mul (continuousOn_div_id hf))
      (d := fun y => W y - W 1 / rexp (κ * logIntegral f 1) * rexp (κ * logIntegral f y))
      (fun t ht => ((hWode t ht).sub ((hEode t ht).const_mul _)).congr_deriv (by ring))
      (mem_Ioi.mpr one_pos) (by rw [div_mul_cancel₀ _ (exp_pos _).ne', sub_self])
    intro x hx
    linarith [h0 x hx]
  set K0 := W 1 / rexp (κ * logIntegral f 1) with hK0
  have hu_eq : ∀ x > 0, u x = (κ * K0) * profile f κ b x := by
    intro x hx
    rw [profile_of_pos hx, hux x hx, hWE x hx]
    field_simp [ne_of_gt hx]
  have hZpos := integral_profile_pos hf hm hfm hfM hκ hb
  have hnorm : (κ * K0) * ∫ y in Ioi 0, profile f κ b y = 1 := by
    rw [← hu1, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => (hu_eq x hx).symm
  intro x hx
  rw [hu_eq x hx, stationaryDensity, eq_div_iff hZpos.ne']
  calc κ * K0 * profile f κ b x * ∫ y in Ioi 0, profile f κ b y
      = profile f κ b x * ((κ * K0) * ∫ y in Ioi 0, profile f κ b y) := by ring
    _ = profile f κ b x := by rw [hnorm, mul_one]

private lemma hasDerivAt_mul_stationaryDensity (hf : ContinuousOn f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y * stationaryDensity f κ b y)
      ((κ * f x - x / b) * stationaryDensity f κ b x) x := by
  set Z := ∫ y in Ioi 0, profile f κ b y with hZ
  have hEq : (fun y => y * stationaryDensity f κ b y) =ᶠ[𝓝 x]
      fun y => rexp (-y / b) * rexp (κ * logIntegral f y) * Z⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [stationaryDensity_of_pos' hy, ← hZ, div_eq_mul_inv]
    have hy0 : y ≠ 0 := ne_of_gt hy
    field_simp
  have h1 : HasDerivAt (fun y => rexp (-y / b)) (rexp (-x / b) * (-1 / b)) x := by
    have : HasDerivAt (fun y : ℝ => -y / b) (-1 / b) x := by
      simpa using ((hasDerivAt_id x).neg.div_const b)
    exact this.exp
  refine (((h1.mul (hasDerivAt_exp_logIntegral hf hx)).mul_const Z⁻¹).congr_of_eventuallyEq
    hEq).congr_deriv ?_
  rw [stationaryDensity_of_pos' hx, ← hZ]
  have hx0 : x ≠ 0 := ne_of_gt hx
  rw [div_eq_mul_inv]
  field_simp
  ring

private lemma eqOn_stationaryDensity_of_eq_const_mul (hf : ContinuousOn f (Ioi 0)) (hm : 0 < m)
    (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y) (hfM : ∀ y > 0, |f y| ≤ M) (hκ : 0 < κ) (hb : 0 < b)
    {u : ℝ → ℝ} {c : ℝ} (hu1 : ∫ x in Ioi 0, u x = 1)
    (hu_eq : ∀ x > 0, u x = c * profile f κ b x) : EqOn u (stationaryDensity f κ b) (Ioi 0) := by
  have hZpos := integral_profile_pos hf hm hfm hfM hκ hb
  have hnorm : c * ∫ y in Ioi 0, profile f κ b y = 1 := by
    rw [← hu1, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => (hu_eq x hx).symm
  intro x hx
  rw [hu_eq x hx, stationaryDensity, eq_div_iff hZpos.ne']
  calc c * profile f κ b x * ∫ y in Ioi 0, profile f κ b y
      = profile f κ b x * (c * ∫ y in Ioi 0, profile f κ b y) := by ring
    _ = profile f κ b x := by rw [hnorm, mul_one]

/-- **Probability current of the degradation-noise operon model.** For a regulation function
$f$, a degradation rate $\gamma$, a production parameter $\kappa_d$ and a noise amplitude
$\sigma$, the current of a function $u$ at $x$ is
$J(x) = (\gamma\kappa_d f(x) - \gamma x)\,u(x) - \frac{\sigma^2}{2} \frac{d}{dx}\big(x\,u(x)\big)$,
where the derivative is read as $0$ at points where $y \mapsto y\,u(y)$ is not differentiable.

Source: introduced here, for the probability current $J$ of
[M. C. Mackey, M. Tyran-Kamińska and R. Yvinec, *Molecular distributions in gene regulatory
dynamics* (§5.1, the current of (46); §5.2, (47))][mackey2010molecular], which is written there
for the Fokker–Planck equation (47) of $dx = \gamma[\kappa_d f(x) - x]\,dt + \sigma\sqrt{x}\,dw$
with the regulation functions of (10); the reading of the derivative at points of
non-differentiability is chosen here. -/
noncomputable def degradationCurrent (f : ℝ → ℝ) (γ κd σ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (γ * κd * f x - γ * x) * u x - σ ^ 2 / 2 * deriv (fun y => y * u y) x

/-- **Stationary density with a reflecting boundary at zero.** For the degradation-noise operon
model with regulation function $f$, degradation rate $\gamma$, production parameter $\kappa_d$ and
noise amplitude $\sigma$, a function $u$ is stationary with a reflecting boundary at $0$ if
$y \mapsto y\,u(y)$ is differentiable at every $x > 0$, the probability current
$J(x) = (\gamma\kappa_d f(x) - \gamma x)\,u(x) - \frac{\sigma^2}{2} \frac{d}{dx}\big(x\,u(x)\big)$
has derivative $0$ at every $x > 0$, and $J(x) \to 0$ as $x \to 0^+$.

Source: introduced here, for the stationary solutions of (47) with a reflecting boundary at $0$ of
[M. C. Mackey, M. Tyran-Kamińska and R. Yvinec, *Molecular distributions in gene regulatory
dynamics* (§5.1: the current of a steady state of (46) is constant, and it vanishes at a
reflecting boundary; §5.2, (47))][mackey2010molecular], which are taken there for the regulation
functions of (10); the classical solution notion is chosen here. -/
def IsReflectingStationary (f : ℝ → ℝ) (γ κd σ : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ x > 0, DifferentiableAt ℝ (fun y => y * u y) x) ∧
  (∀ x > 0, HasDerivAt (degradationCurrent f γ κd σ u) 0 x) ∧
  Tendsto (degradationCurrent f γ κd σ u) (𝓝[>] 0) (𝓝 0)

private lemma degradationCurrent_stationaryDensity (hf : ContinuousOn f (Ioi 0)) {γ κd σ : ℝ}
    (hσ : σ ≠ 0) {x : ℝ} (hx : 0 < x) :
    degradationCurrent f γ κd σ
      (stationaryDensity f (2 * γ * κd / σ ^ 2) (σ ^ 2 / (2 * γ))) x = 0 := by
  unfold degradationCurrent
  rw [(hasDerivAt_mul_stationaryDensity hf hx).deriv]
  field_simp
  ring

private theorem isReflectingStationary_stationaryDensity (hf : ContinuousOn f (Ioi 0)) {γ κd σ : ℝ}
    (hσ : σ ≠ 0) :
    IsReflectingStationary f γ κd σ
      (stationaryDensity f (2 * γ * κd / σ ^ 2) (σ ^ 2 / (2 * γ))) := by
  have hJ := fun x (hx : 0 < x) => degradationCurrent_stationaryDensity (γ := γ) (κd := κd) hf hσ hx
  refine ⟨fun x hx => (hasDerivAt_mul_stationaryDensity hf hx).differentiableAt, fun x hx => ?_, ?_⟩
  · refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hJ y hy
  · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hJ y hy).symm)

private theorem eqOn_stationaryDensity_of_isReflectingStationary (hf : ContinuousOn f (Ioi 0))
    (hm : 0 < m) (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y) (hfM : ∀ y > 0, |f y| ≤ M) {γ κd σ : ℝ}
    (hγ : 0 < γ) (hκd : 0 < κd) (hσ : σ ≠ 0) {u : ℝ → ℝ}
    (hu1 : ∫ x in Ioi 0, u x = 1) (hst : IsReflectingStationary f γ κd σ u) :
    EqOn u (stationaryDensity f (2 * γ * κd / σ ^ 2) (σ ^ 2 / (2 * γ))) (Ioi 0) := by
  obtain ⟨hdiff, hJd, hJlim⟩ := hst
  set J := degradationCurrent f γ κd σ u with hJdef
  have hJc : ∀ x > 0, J x = J 1 := fun x hx =>
    IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
      (fun y (hy : y ∈ Ioi (0:ℝ)) => (hJd y hy).differentiableAt.differentiableWithinAt)
      (fun y (hy : y ∈ Ioi (0:ℝ)) => (hJd y hy).deriv) (mem_Ioi.mpr hx) (mem_Ioi.mpr one_pos)
  have hJ1 : J 1 = 0 := by
    have h2 : Tendsto J (𝓝[>] 0) (𝓝 (J 1)) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy => (hJc y hy).symm)
    exact tendsto_nhds_unique h2 hJlim
  set κe := 2 * γ * κd / σ ^ 2 with hκe
  set bw := σ ^ 2 / (2 * γ) with hbw
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hκe0 : 0 < κe := by positivity
  have hbw0 : 0 < bw := by positivity
  -- the ODE for v = x u
  have hv : ∀ x > 0, HasDerivAt (fun y => y * u y) ((κe * (f x / x) - 1 / bw) * (x * u x)) x := by
    intro x hx
    have hd := (hdiff x hx).hasDerivAt
    have hJx : J x = 0 := (hJc x hx).trans hJ1
    simp only [hJdef, degradationCurrent] at hJx
    convert hd using 1
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hγ0 : γ ≠ 0 := ne_of_gt hγ
    rw [hκe, hbw]
    field_simp
    linear_combination 2 * hJx
  have hY : ∀ x > 0, HasDerivAt (fun y => rexp (-y / bw) * rexp (κe * logIntegral f y))
      ((κe * (f x / x) - 1 / bw) * (rexp (-x / bw) * rexp (κe * logIntegral f x))) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => rexp (-y / bw)) (rexp (-x / bw) * (-1 / bw)) x := by
      have : HasDerivAt (fun y : ℝ => -y / bw) (-1 / bw) x := by
        simpa using ((hasDerivAt_id x).neg.div_const bw)
      exact this.exp
    convert h1.mul (hasDerivAt_exp_logIntegral hf hx) using 1
    ring
  have hY1 : rexp (-1 / bw) * rexp (κe * logIntegral f 1) ≠ 0 :=
    (mul_pos (exp_pos _) (exp_pos _)).ne'
  have hvY : ∀ x > 0, x * u x = 1 * u 1 / (rexp (-1 / bw) * rexp (κe * logIntegral f 1)) *
      (rexp (-x / bw) * rexp (κe * logIntegral f x)) := by
    have h0 := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Ioi
      (g := fun x => κe * (f x / x) - 1 / bw)
      ((continuousOn_const.mul (continuousOn_div_id hf)).sub continuousOn_const)
      (d := fun y => y * u y - 1 * u 1 / (rexp (-1 / bw) * rexp (κe * logIntegral f 1)) *
        (rexp (-y / bw) * rexp (κe * logIntegral f y)))
      (fun t ht => ((hv t ht).sub ((hY t ht).const_mul _)).congr_deriv (by ring))
      (mem_Ioi.mpr one_pos) (by rw [div_mul_cancel₀ _ hY1, sub_self])
    intro x hx
    linarith [h0 x hx]
  refine eqOn_stationaryDensity_of_eq_const_mul hf hm hfm hfM hκe0 hbw0 hu1 (c := 1 * u 1 /
    (rexp (-1 / bw) * rexp (κe * logIntegral f 1))) fun x hx => ?_
  rw [profile_of_pos hx]
  have h := hvY x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  calc u x = (x * u x) / x := by field_simp
    _ = _ := by rw [h]; ring

/-- **Inducible operon regulation function.** For real constants $K$ and $n$, this is the function
$f(x) = (1 + x^n)/(K + x^n)$. Here $x^n$ is the real power: $x^n = e^{n \log x}$ for $x > 0$,
$0^n = 0$ for $n \ne 0$, $0^0 = 1$, and $x^n = |x|^n \cos(n\pi)$ for $x < 0$; a quotient by $0$
is read as $0$.

Source: introduced here, for the inducible regulation function of
[M. C. Mackey, M. Tyran-Kamińska and R. Yvinec, *Molecular distributions in gene regulatory
dynamics* (§2.2.1, (2); §2.3, (10) with Table 1)][mackey2010molecular], which is stated there in
terms of a dimensionless effector level, for $K = 1 + K_2 R_{tot}$ ($K_2$ an equilibrium constant
and $R_{tot}$ the total repressor level) and $n$ the effective number of effector molecules that
inactivate a repressor. -/
noncomputable def inducibleRegulation (K n x : ℝ) : ℝ := (1 + x ^ n) / (K + x ^ n)

variable {K n : ℝ}

private lemma inducibleRegulation_le_one (hK : 1 ≤ K) {x : ℝ} (hx : 0 < x) :
    inducibleRegulation K n x ≤ 1 := by
  have hxn : 0 < x ^ n := rpow_pos_of_pos hx n
  rw [inducibleRegulation, div_le_one (by linarith)]
  linarith

private lemma inv_le_inducibleRegulation (hK : 1 ≤ K) {x : ℝ} (hx : 0 < x) :
    K⁻¹ ≤ inducibleRegulation K n x := by
  have hxn : 0 < x ^ n := rpow_pos_of_pos hx n
  have hK0 : 0 < K := by linarith
  rw [inducibleRegulation, inv_eq_one_div, div_le_div_iff₀ hK0 (by linarith)]
  nlinarith

private lemma continuousOn_inducibleRegulation (hK : 0 < K) :
    ContinuousOn (inducibleRegulation K n) (Ioi 0) := by
  have hc : ContinuousOn (fun x : ℝ => x ^ n) (Ioi 0) := fun x hx =>
    (continuousAt_rpow_const x n (Or.inl (ne_of_gt hx))).continuousWithinAt
  refine (continuousOn_const.add hc).div (continuousOn_const.add hc) fun x hx => ?_
  have : 0 < x ^ n := rpow_pos_of_pos hx n
  positivity

private lemma logIntegral_inducibleRegulation (hK : 0 < K) (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    logIntegral (inducibleRegulation K n) x =
      K⁻¹ * log x + (1 - K⁻¹) / n * (log (K + x ^ n) - log (K + 1)) := by
  have hpos : ∀ y ∈ uIcc 1 x, 0 < y := by
    intro y hy
    rcases le_total 1 x with h | h
    · rw [uIcc_of_le h] at hy; linarith [hy.1]
    · rw [uIcc_of_ge h] at hy; linarith [hy.1]
  set G : ℝ → ℝ := fun y => K⁻¹ * log y + (1 - K⁻¹) / n * log (K + y ^ n) with hG
  have hGd : ∀ y ∈ uIcc 1 x, HasDerivAt G (inducibleRegulation K n y / y) y := by
    intro y hy
    have hy0 : 0 < y := hpos y hy
    have hyn : 0 < y ^ n := rpow_pos_of_pos hy0 n
    have h1 : HasDerivAt (fun y => K + y ^ n) (n * y ^ (n - 1)) y := by
      simpa using (hasDerivAt_rpow_const (p := n) (Or.inl (ne_of_gt hy0))).const_add K
    have h2 := ((hasDerivAt_log (ne_of_gt hy0)).const_mul K⁻¹).add
      ((h1.log (by positivity)).const_mul ((1 - K⁻¹) / n))
    convert h2 using 1
    rw [inducibleRegulation, rpow_sub_one (ne_of_gt hy0)]
    have hKy : K + y ^ n ≠ 0 := by positivity
    field_simp
    ring
  have hint : IntervalIntegrable (fun y => inducibleRegulation K n y / y) volume 1 x := by
    refine (ContinuousOn.div ((continuousOn_inducibleRegulation hK).mono fun y hy => hpos y hy)
      continuousOn_id fun y hy => ne_of_gt (hpos y hy)).intervalIntegrable
  unfold logIntegral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd hint]
  simp only [hG, log_one, one_rpow, mul_zero, zero_add]
  ring

private lemma profile_inducibleRegulation (hK : 0 < K) (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) :
    profile (inducibleRegulation K n) κ b x = (K + 1) ^ (-(κ / n * (1 - 1 / K))) *
      (rexp (-x / b) * x ^ (κ / K - 1) * (K + x ^ n) ^ (κ / n * (1 - 1 / K))) := by
  rw [profile_of_pos hx, logIntegral_inducibleRegulation hK hn hx]
  have hxn : 0 < K + x ^ n := by have := rpow_pos_of_pos hx n; linarith
  have hK1 : 0 < K + 1 := by linarith
  rw [rpow_def_of_pos hK1 (-(κ / n * (1 - 1 / K))), rpow_def_of_pos hxn (κ / n * (1 - 1 / K)),
    rpow_def_of_pos hx (κ / K - 1)]
  have hinv : x⁻¹ = rexp (-log x) := by rw [exp_neg, exp_log hx]
  rw [hinv]
  have e1 : rexp (-log x) * rexp (-x / b) *
      rexp (κ * (K⁻¹ * log x + (1 - K⁻¹) / n * (log (K + x ^ n) - log (K + 1)))) =
      rexp (-log x + -x / b + κ * (K⁻¹ * log x + (1 - K⁻¹) / n * (log (K + x ^ n) -
        log (K + 1)))) := by rw [exp_add, exp_add]
  have e2 : rexp (log (K + 1) * -(κ / n * (1 - 1 / K))) * (rexp (-x / b) *
      rexp (log x * (κ / K - 1)) * rexp (log (K + x ^ n) * (κ / n * (1 - 1 / K)))) =
      rexp (log (K + 1) * -(κ / n * (1 - 1 / K)) + (-x / b + log x * (κ / K - 1) +
        log (K + x ^ n) * (κ / n * (1 - 1 / K)))) := by rw [exp_add, exp_add, exp_add]
  rw [e1, e2]
  congr 1
  field_simp
  ring

private theorem stationaryDensity_inducibleRegulation (hK : 0 < K) (hn : n ≠ 0) {x : ℝ}
    (hx : 0 < x) :
    stationaryDensity (inducibleRegulation K n) κ b x =
      rexp (-x / b) * x ^ (κ / K - 1) * (K + x ^ n) ^ (κ / n * (1 - 1 / K)) /
        ∫ y in Ioi 0, rexp (-y / b) * y ^ (κ / K - 1) * (K + y ^ n) ^ (κ / n * (1 - 1 / K)) := by
  have hc : 0 < (K + 1) ^ (-(κ / n * (1 - 1 / K))) := rpow_pos_of_pos (by linarith) _
  have hint : ∫ y in Ioi 0, profile (inducibleRegulation K n) κ b y =
      (K + 1) ^ (-(κ / n * (1 - 1 / K))) * ∫ y in Ioi 0, rexp (-y / b) * y ^ (κ / K - 1) *
        (K + y ^ n) ^ (κ / n * (1 - 1 / K)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy => profile_inducibleRegulation hK hn hy
  rw [stationaryDensity, hint, profile_inducibleRegulation hK hn hx, mul_div_mul_left _ _ hc.ne']

private lemma hasDerivAt_stationaryDensity (hf : ContinuousOn f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (stationaryDensity f κ b)
      (stationaryDensity f κ b x * (κ * f x / x - 1 / b - 1 / x)) x := by
  set Z := ∫ y in Ioi 0, profile f κ b y with hZ
  have hEq : stationaryDensity f κ b =ᶠ[𝓝 x]
      fun y => y⁻¹ * rexp (-y / b) * rexp (κ * logIntegral f y) * Z⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [stationaryDensity_of_pos' hy, ← hZ, div_eq_mul_inv]
  have h1 : HasDerivAt (fun y => rexp (-y / b)) (rexp (-x / b) * (-1 / b)) x := by
    have : HasDerivAt (fun y : ℝ => -y / b) (-1 / b) x := by
      simpa using ((hasDerivAt_id x).neg.div_const b)
    exact this.exp
  have h0 : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv (ne_of_gt hx)
  refine ((((h0.mul h1).mul (hasDerivAt_exp_logIntegral hf hx)).mul_const Z⁻¹).congr_of_eventuallyEq
    hEq).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [stationaryDensity_of_pos' hx, ← hZ, div_eq_mul_inv]
  have hx0 : x ≠ 0 := ne_of_gt hx
  field_simp
  ring

private theorem deriv_stationaryDensity_eq_zero_iff (hf : ContinuousOn f (Ioi 0)) (hm : 0 < m)
    (hfm : ∀ y ∈ Ioc 0 1, m ≤ f y) (hfM : ∀ y > 0, |f y| ≤ M) (hκ : 0 < κ) (hb : 0 < b)
    {x : ℝ} (hx : 0 < x) :
    deriv (stationaryDensity f κ b) x = 0 ↔ 1 / κ * (x / b + 1) = f x := by
  rw [(hasDerivAt_stationaryDensity hf hx).deriv]
  have hpos : 0 < stationaryDensity f κ b x :=
    div_pos (profile_pos hx) (integral_profile_pos hf hm hfm hfM hκ hb)
  rw [mul_eq_zero, or_iff_right hpos.ne']
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hκ0 : κ ≠ 0 := ne_of_gt hκ
  have hb0 : b ≠ 0 := ne_of_gt hb
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [← h]
    field_simp
    ring

section Bimodality

private noncomputable def burstLevel (K n b x : ℝ) : ℝ := (x + b) * (K + x ^ n) / (b * (1 + x ^ n))

private noncomputable def tangency (K n b x : ℝ) : ℝ :=
  x ^ (2 * n) - (K - 1) * (n - (K + 1) / (K - 1)) * x ^ n - n * b * (K - 1) * x ^ (n - 1) + K

private lemma hasDerivAt_burstLevel (hK : 1 < K) (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (burstLevel K n b) (tangency K n b x / (b * (1 + x ^ n) ^ 2)) x := by
  have hxn : 0 < x ^ n := rpow_pos_of_pos hx n
  have h1 : HasDerivAt (fun y => y ^ n) (n * x ^ (n - 1)) x := hasDerivAt_rpow_const (Or.inl hx.ne')
  have hN : HasDerivAt (fun y => (y + b) * (K + y ^ n))
      (1 * (K + x ^ n) + (x + b) * (n * x ^ (n - 1))) x :=
    ((hasDerivAt_id x).add_const b).mul (h1.const_add K)
  have hD : HasDerivAt (fun y => b * (1 + y ^ n)) (b * (n * x ^ (n - 1))) x :=
    (h1.const_add 1).const_mul b
  have hD0 : b * (1 + x ^ n) ≠ 0 := by positivity
  have := hN.div hD hD0
  have e : burstLevel K n b = fun y => (y + b) * (K + y ^ n) / (b * (1 + y ^ n)) := rfl
  rw [e]
  refine this.congr_deriv ?_
  unfold tangency
  rw [rpow_sub_one hx.ne', show x ^ (2 * n) = x ^ n * x ^ n by rw [two_mul, rpow_add hx]]
  have hK1 : K - 1 ≠ 0 := by linarith
  have hx0 : x ≠ 0 := hx.ne'
  field_simp
  ring

private lemma continuousOn_burstLevel (hb : 0 < b) : ContinuousOn (burstLevel K n b) (Ioi 0) := by
  have hc : ContinuousOn (fun x : ℝ => x ^ n) (Ioi 0) := fun x hx =>
    (continuousAt_rpow_const x n (Or.inl (ne_of_gt hx))).continuousWithinAt
  refine ((continuousOn_id.add continuousOn_const).mul (continuousOn_const.add hc)).div
    (continuousOn_const.mul (continuousOn_const.add hc)) fun x hx => ?_
  have : 0 < x ^ n := rpow_pos_of_pos hx n
  positivity

private lemma continuousOn_tangency : ContinuousOn (tangency K n b) (Ioi 0) := by
  have hc : ∀ q : ℝ, ContinuousOn (fun x : ℝ => x ^ q) (Ioi 0) := fun q x hx =>
    (continuousAt_rpow_const x q (Or.inl (ne_of_gt hx))).continuousWithinAt
  unfold tangency
  exact (((hc _).sub (continuousOn_const.mul (hc _))).sub (continuousOn_const.mul (hc _))).add
    continuousOn_const

private lemma lt_burstLevel (hK : 1 < K) (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    x / b + 1 < burstLevel K n b x := by
  have hxn : 0 < x ^ n := rpow_pos_of_pos hx n
  rw [burstLevel, lt_div_iff₀ (by positivity)]
  have e : (x / b + 1) * (b * (1 + x ^ n)) = (x + b) * (1 + x ^ n) := by
    field_simp
  rw [e]
  have hxb : 0 < x + b := by linarith
  exact mul_lt_mul_of_pos_left (by linarith) hxb

private lemma tendsto_burstLevel_zero (hb : 0 < b) (hn : 0 < n) :
    Tendsto (burstLevel K n b) (𝓝[>] 0) (𝓝 K) := by
  have hpow : Tendsto (fun x : ℝ => x ^ n) (𝓝[>] 0) (𝓝 0) := by
    have := (continuousAt_rpow_const 0 n (Or.inr hn.le)).tendsto
    rw [zero_rpow hn.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    (continuous_id.tendsto 0)
  have := ((hid.add_const b).mul (hpow.const_add K)).div ((hpow.const_add 1).const_mul b)
    (by simp [hb.ne'])
  simp only [zero_add, add_zero, mul_one] at this
  rwa [mul_div_cancel_left₀ _ hb.ne'] at this

private lemma tendsto_tangency_zero (hn : 1 < n) :
    Tendsto (tangency K n b) (𝓝[>] 0) (𝓝 K) := by
  have hpow : ∀ q : ℝ, 0 < q → Tendsto (fun x : ℝ => x ^ q) (𝓝[>] 0) (𝓝 0) := by
    intro q hq
    have := (continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto
    rw [zero_rpow hq.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := ((((hpow (2 * n) (by linarith)).sub ((hpow n (by linarith)).const_mul
    ((K - 1) * (n - (K + 1) / (K - 1))))).sub ((hpow (n - 1) (by linarith)).const_mul
    (n * b * (K - 1)))).add_const K)
  simp only [mul_zero, sub_zero, zero_add] at h
  exact h

private lemma one_lt_of_tangency_zeros (hK : 1 < K) (hb : 0 < b) (hn : 0 < n) {x₁ x₂ : ℝ}
    (h0 : 0 < x₁) (h12 : x₁ < x₂) (hz1 : tangency K n b x₁ = 0) (hz2 : tangency K n b x₂ = 0) :
    1 < n := by
  by_contra h
  rw [not_lt] at h
  have hK1 : K - 1 ≠ 0 := by linarith
  have hc1 : (K - 1) * (n - (K + 1) / (K - 1)) = (K - 1) * n - (K + 1) := by
    field_simp
  have hc1' : (K - 1) * (n - (K + 1) / (K - 1)) ≤ 0 := by rw [hc1]; nlinarith
  have hx2 : 0 < x₂ := h0.trans h12
  have e1 : x₁ ^ (2 * n) < x₂ ^ (2 * n) := rpow_lt_rpow h0.le h12 (by linarith)
  have e2 : x₁ ^ n ≤ x₂ ^ n := rpow_le_rpow h0.le h12.le hn.le
  have e3 : x₂ ^ (n - 1) ≤ x₁ ^ (n - 1) := rpow_le_rpow_of_nonpos h0 h12.le (by linarith)
  have hc2 : 0 < n * b * (K - 1) := by
    have : 0 < K - 1 := by linarith
    positivity
  have : tangency K n b x₁ < tangency K n b x₂ := by
    unfold tangency
    nlinarith [mul_le_mul_of_nonpos_left e2 hc1', mul_le_mul_of_nonneg_left e3 hc2.le]
  linarith

private lemma deriv_burstLevel (hK : 1 < K) (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    deriv (burstLevel K n b) x = tangency K n b x / (b * (1 + x ^ n) ^ 2) :=
  (hasDerivAt_burstLevel hK hb hx).deriv

private lemma burstLevel_shape (hK : 1 < K) (hb : 0 < b) (hn : 0 < n) {x₁ x₂ : ℝ} (h0 : 0 < x₁)
    (h12 : x₁ < x₂) (hroots : ∀ x > 0, tangency K n b x = 0 ↔ x = x₁ ∨ x = x₂) :
    StrictMonoOn (burstLevel K n b) (Ioc 0 x₁) ∧ StrictMonoOn (burstLevel K n b) (Ici x₂) ∧
      (burstLevel K n b x₂ < burstLevel K n b x₁ →
        StrictAntiOn (burstLevel K n b) (Icc x₁ x₂)) := by
  have hx2 : 0 < x₂ := h0.trans h12
  have hn1 : 1 < n := one_lt_of_tangency_zeros hK hb hn h0 h12 ((hroots x₁ h0).mpr (Or.inl rfl))
    ((hroots x₂ hx2).mpr (Or.inr rfl))
  have hden : ∀ x > 0, 0 < b * (1 + x ^ n) ^ 2 := fun x hx => by
    have := rpow_pos_of_pos hx n; positivity
  have hcontB : ∀ s ⊆ Ioi (0:ℝ), ContinuousOn (burstLevel K n b) s := fun s hs =>
    (continuousOn_burstLevel hb).mono hs
  have hcontP : ∀ s ⊆ Ioi (0:ℝ), ContinuousOn (tangency K n b) s := fun s hs =>
    continuousOn_tangency.mono hs
  -- the sign of `tangency` on `(0, x₁)`
  have hP1 : ∀ x ∈ Ioo 0 x₁, 0 < tangency K n b x := by
    have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < tangency K n b x ∧ x ∈ Ioo 0 x₁ :=
      ((tendsto_tangency_zero hn1).eventually (lt_mem_nhds (by linarith))).and
        (Ioo_mem_nhdsGT h0)
    obtain ⟨a, ha, ha'⟩ := hev.exists
    intro x hx
    have hs := isPreconnected_Ioo.sign_eq_of_continuousOn (hcontP _ fun y hy => hy.1)
      (fun y hy h => by rcases (hroots y hy.1).mp h with h | h <;> linarith [hy.2]) hx ha'
    rw [_root_.sign_pos ha] at hs
    exact _root_.sign_eq_one_iff.mp hs
  have hmono1 : StrictMonoOn (burstLevel K n b) (Ioc 0 x₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 x₁) (hcontB _ fun x hx => hx.1) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [deriv_burstLevel hK hb hx.1]
    exact div_pos (hP1 x hx) (hden x hx.1)
  -- the sign of `tangency` on `(x₂, ∞)`
  have hP3 : ∀ x ∈ Ioi x₂, 0 < tangency K n b x := by
    have hne : ∀ x ∈ Ioi x₂, tangency K n b x ≠ 0 := fun x hx h => by
      rcases (hroots x (hx2.trans hx)).mp h with h | h <;> linarith [mem_Ioi.mp hx]
    have ha : x₂ + 1 ∈ Ioi x₂ := mem_Ioi.mpr (by linarith)
    have hsgn : ∀ x ∈ Ioi x₂, SignType.sign (tangency K n b x) =
        SignType.sign (tangency K n b (x₂ + 1)) := fun x hx =>
      isPreconnected_Ioi.sign_eq_of_continuousOn (hcontP _ fun y hy => hx2.trans hy) hne hx ha
    rcases lt_or_gt_of_ne (hne _ ha) with hneg1 | hpos1
    swap
    · intro x hx
      have hs := hsgn x hx
      rw [_root_.sign_pos hpos1] at hs
      exact _root_.sign_eq_one_iff.mp hs
    exfalso
    have hneg : ∀ x ∈ Ioi x₂, tangency K n b x < 0 := fun x hx => by
      have hs := hsgn x hx
      rw [_root_.sign_neg hneg1] at hs
      exact _root_.sign_eq_neg_one_iff.mp hs
    have hanti : StrictAntiOn (burstLevel K n b) (Ici x₂) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici x₂) (hcontB _ fun x hx => hx2.trans_le hx) ?_
      intro x hx
      rw [interior_Ici] at hx
      rw [deriv_burstLevel hK hb (hx2.trans hx)]
      exact div_neg_of_neg_of_pos (hneg x hx) (hden x (hx2.trans hx))
    set X := max (x₂ + 1) (b * burstLevel K n b x₂) with hX
    have hX2 : x₂ < X := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hX2.le) hX2
    have h2 := lt_burstLevel (n := n) hK hb (hx2.trans hX2)
    have h3 : burstLevel K n b x₂ ≤ X / b := by
      rw [le_div_iff₀ hb, mul_comm]; exact le_max_right _ _
    linarith
  have hmono3 : StrictMonoOn (burstLevel K n b) (Ici x₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici x₂) (hcontB _ fun x hx => hx2.trans_le hx) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [deriv_burstLevel hK hb (hx2.trans hx)]
    exact div_pos (hP3 x hx) (hden x (hx2.trans hx))
  -- the sign of `tangency` on `(x₁, x₂)`
  have hne2 : ∀ x ∈ Ioo x₁ x₂, tangency K n b x ≠ 0 := fun x hx h => by
    rcases (hroots x (h0.trans hx.1)).mp h with h | h <;> linarith [hx.1, hx.2]
  refine ⟨hmono1, hmono3, fun hlt => ?_⟩
  have hP2 : ∀ x ∈ Ioo x₁ x₂, tangency K n b x < 0 := by
    have hm : (x₁ + x₂) / 2 ∈ Ioo x₁ x₂ := ⟨by linarith, by linarith⟩
    have hsgn : ∀ x ∈ Ioo x₁ x₂, SignType.sign (tangency K n b x) =
        SignType.sign (tangency K n b ((x₁ + x₂) / 2)) := fun x hx =>
      isPreconnected_Ioo.sign_eq_of_continuousOn (hcontP _ fun y hy => h0.trans hy.1) hne2 hx hm
    rcases lt_or_gt_of_ne (hne2 _ hm) with hneg1 | hpos1
    · intro x hx
      have hs := hsgn x hx
      rw [_root_.sign_neg hneg1] at hs
      exact _root_.sign_eq_neg_one_iff.mp hs
    exfalso
    have hpos : ∀ x ∈ Ioo x₁ x₂, 0 < tangency K n b x := fun x hx => by
      have hs := hsgn x hx
      rw [_root_.sign_pos hpos1] at hs
      exact _root_.sign_eq_one_iff.mp hs
    have hmono : StrictMonoOn (burstLevel K n b) (Icc x₁ x₂) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc x₁ x₂) (hcontB _ fun x hx => h0.trans_le hx.1) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [deriv_burstLevel hK hb (h0.trans hx.1)]
      exact div_pos (hpos x hx) (hden x (h0.trans hx.1))
    have := hmono (left_mem_Icc.mpr h12.le) (right_mem_Icc.mpr h12.le) h12
    linarith
  refine strictAntiOn_of_deriv_neg (convex_Icc x₁ x₂) (hcontB _ fun x hx => h0.trans_le hx.1) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [deriv_burstLevel hK hb (h0.trans hx.1)]
  exact div_neg_of_neg_of_pos (hP2 x hx) (hden x (h0.trans hx.1))

private lemma inducibleRegulation_pos (hK : 0 < K) {x : ℝ} (hx : 0 < x) :
    0 < inducibleRegulation K n x := by
  have : 0 < x ^ n := rpow_pos_of_pos hx n
  unfold inducibleRegulation; positivity

private lemma abs_inducibleRegulation_le (hK : 1 ≤ K) {x : ℝ} (hx : 0 < x) :
    |inducibleRegulation K n x| ≤ 1 := by
  rw [abs_of_pos (inducibleRegulation_pos (by linarith) hx)]
  exact inducibleRegulation_le_one hK hx

private lemma inducible_hyps (hK : 1 < K) :
    ContinuousOn (inducibleRegulation K n) (Ioi 0) ∧
      (∀ y ∈ Ioc (0:ℝ) 1, K⁻¹ ≤ inducibleRegulation K n y) ∧
      ∀ y > 0, |inducibleRegulation K n y| ≤ 1 :=
  ⟨continuousOn_inducibleRegulation (by linarith),
    fun y hy => inv_le_inducibleRegulation hK.le hy.1,
    fun y hy => abs_inducibleRegulation_le hK.le hy⟩

private lemma stationaryDensity_inducible_pos (hK : 1 < K) (hκ : 0 < κ) (hb : 0 < b) {x : ℝ}
    (hx : 0 < x) :
    0 < stationaryDensity (inducibleRegulation K n) κ b x := by
  obtain ⟨hf, hfm, hfM⟩ := inducible_hyps (n := n) hK
  exact div_pos (profile_pos hx) (integral_profile_pos hf (inv_pos.mpr (by linarith)) hfm hfM hκ hb)

private lemma hasDerivAt_stationaryDensity_inducible (hK : 1 < K) (hb : 0 < b) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (stationaryDensity (inducibleRegulation K n) κ b)
      (stationaryDensity (inducibleRegulation K n) κ b x * inducibleRegulation K n x *
        (κ - burstLevel K n b x) / x) x := by
  have h := hasDerivAt_stationaryDensity (κ := κ) (b := b)
    (continuousOn_inducibleRegulation (n := n) (by linarith : (0:ℝ) < K)) hx
  refine h.congr_deriv ?_
  unfold inducibleRegulation burstLevel
  have hxn := rpow_pos_of_pos hx n
  have hx0 : x ≠ 0 := hx.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hK0 : (0:ℝ) < K := by linarith
  have h1 : K + x ^ n ≠ 0 := by positivity
  have h2 : 1 + x ^ n ≠ 0 := by positivity
  field_simp
  ring

private lemma strictMonoOn_sd {p q : ℝ} (hK : 1 < K) (hκ : 0 < κ) (hb : 0 < b) (hp : 0 < p)
    (h : ∀ x ∈ Ioo p q, burstLevel K n b x < κ) :
    StrictMonoOn (stationaryDensity (inducibleRegulation K n) κ b) (Icc p q) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc p q) ?_ ?_
  · intro x hx
    exact (hasDerivAt_stationaryDensity_inducible (κ := κ) (n := n) hK hb
      (hp.trans_le hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hp.trans hx.1
    rw [(hasDerivAt_stationaryDensity_inducible hK hb hx0).deriv]
    have := stationaryDensity_inducible_pos (n := n) hK hκ hb hx0
    have := inducibleRegulation_pos (n := n) (by linarith : (0:ℝ) < K) hx0
    have := h x hx
    have : 0 < κ - burstLevel K n b x := by linarith
    positivity

private lemma strictAntiOn_sd {p q : ℝ} (hK : 1 < K) (hκ : 0 < κ) (hb : 0 < b) (hp : 0 < p)
    (h : ∀ x ∈ Ioo p q, κ < burstLevel K n b x) :
    StrictAntiOn (stationaryDensity (inducibleRegulation K n) κ b) (Icc p q) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc p q) ?_ ?_
  · intro x hx
    exact (hasDerivAt_stationaryDensity_inducible (κ := κ) (n := n) hK hb
      (hp.trans_le hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := hp.trans hx.1
    rw [(hasDerivAt_stationaryDensity_inducible hK hb hx0).deriv]
    have h1 := stationaryDensity_inducible_pos (n := n) hK hκ hb hx0
    have h2 := inducibleRegulation_pos (n := n) (by linarith : (0:ℝ) < K) hx0
    have h3 : κ - burstLevel K n b x < 0 := by linarith [h x hx]
    have : stationaryDensity (inducibleRegulation K n) κ b x * inducibleRegulation K n x *
        (κ - burstLevel K n b x) < 0 := mul_neg_of_pos_of_neg (mul_pos h1 h2) h3
    exact div_neg_of_neg_of_pos this hx0

private lemma not_isLocalMax_of_strictMonoOn {g : ℝ → ℝ} {c q : ℝ} (hcq : c < q)
    (h : StrictMonoOn g (Icc c q)) : ¬ IsLocalMax g c := by
  intro hmax
  have hev : ∀ᶠ y in 𝓝[>] c, g y ≤ g c ∧ y ∈ Ioo c q :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds hmax).and (Ioo_mem_nhdsGT hcq)
  obtain ⟨y, hy1, hy2⟩ := hev.exists
  have := h ⟨le_rfl, hcq.le⟩ ⟨hy2.1.le, hy2.2.le⟩ hy2.1
  linarith

private lemma burstLevel_eq_of_isLocalMax (hK : 1 < K) (hκ : 0 < κ) (hb : 0 < b) {x : ℝ}
    (hx : 0 < x)
    (hmax : IsLocalMax (stationaryDensity (inducibleRegulation K n) κ b) x) :
    burstLevel K n b x = κ := by
  have h := hmax.hasDerivAt_eq_zero (hasDerivAt_stationaryDensity_inducible hK hb hx)
  have h1 := stationaryDensity_inducible_pos (n := n) hK hκ hb hx
  have h2 := inducibleRegulation_pos (n := n) (by linarith : (0:ℝ) < K) hx
  rw [div_eq_zero_iff, mul_eq_zero, mul_eq_zero] at h
  rcases h with ((h | h) | h) | h
  · exact absurd h h1.ne'
  · exact absurd h h2.ne'
  · linarith
  · exact absurd h hx.ne'

private lemma K_le_burstLevel (hb : 0 < b) (hn : 0 < n) {x₁ : ℝ}
    (hmono : StrictMonoOn (burstLevel K n b) (Ioc 0 x₁)) {x : ℝ} (hx : x ∈ Ioc 0 x₁) :
    K < burstLevel K n b x := by
  have hle : ∀ y ∈ Ioc 0 x₁, K ≤ burstLevel K n b y := by
    intro y hy
    refine le_of_tendsto (tendsto_burstLevel_zero hb hn) ?_
    filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
    exact hmono.monotoneOn ⟨hz.1, hz.2.le.trans hy.2⟩ hy hz.2.le
  have hx2 : x / 2 ∈ Ioc 0 x₁ := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  exact (hle _ hx2).trans_lt (hmono hx2 hx (by linarith [hx.1]))

private lemma integral_explicit_pos (hK : 1 < K) (hn : n ≠ 0) (hκ : 0 < κ) (hb : 0 < b) :
    0 < ∫ y in Ioi 0, rexp (-y / b) * y ^ (κ / K - 1) * (K + y ^ n) ^ (κ / n * (1 - 1 / K)) := by
  obtain ⟨hf, hfm, hfM⟩ := inducible_hyps (n := n) hK
  have hZ := integral_profile_pos hf (inv_pos.mpr (by linarith)) hfm hfM hκ hb
  have hint : ∫ y in Ioi 0, profile (inducibleRegulation K n) κ b y =
      (K + 1) ^ (-(κ / n * (1 - 1 / K))) * ∫ y in Ioi 0, rexp (-y / b) * y ^ (κ / K - 1) *
        (K + y ^ n) ^ (κ / n * (1 - 1 / K)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy =>
      profile_inducibleRegulation (by linarith) hn hy
  rw [hint] at hZ
  have hc : 0 < (K + 1) ^ (-(κ / n * (1 - 1 / K))) := rpow_pos_of_pos (by linarith) _
  exact pos_of_mul_pos_right hZ hc.le

private lemma tendsto_explicit_rest (hK : 1 < K) (hn : 0 < n) (I : ℝ) :
    Tendsto (fun x : ℝ => rexp (-x / b) * (K + x ^ n) ^ (κ / n * (1 - 1 / K)) / I) (𝓝[>] 0)
      (𝓝 (K ^ (κ / n * (1 - 1 / K)) / I)) := by
  have hpow : Tendsto (fun x : ℝ => x ^ n) (𝓝[>] 0) (𝓝 0) := by
    have := (continuousAt_rpow_const 0 n (Or.inr hn.le)).tendsto
    rw [zero_rpow hn.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hexp : Tendsto (fun x : ℝ => rexp (-x / b)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous (fun x : ℝ => rexp (-x / b)) := by fun_prop
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have h2 : Tendsto (fun x : ℝ => (K + x ^ n) ^ (κ / n * (1 - 1 / K))) (𝓝[>] 0)
      (𝓝 (K ^ (κ / n * (1 - 1 / K)))) := by
    have := (hpow.const_add K).rpow_const (p := κ / n * (1 - 1 / K)) (Or.inl (by simp; linarith))
    simpa using this
  have := (hexp.mul h2).div_const I
  simpa using this

private theorem stationaryDensity_inducible_tendsto_top (hK : 1 < K) (hn : 0 < n) (hκ : 0 < κ)
    (hb : 0 < b) (hκK : κ < K) :
    Tendsto (stationaryDensity (inducibleRegulation K n) κ b) (𝓝[>] 0) atTop := by
  set I := ∫ y in Ioi 0, rexp (-y / b) * y ^ (κ / K - 1) * (K + y ^ n) ^ (κ / n * (1 - 1 / K))
  have hI := integral_explicit_pos (n := n) hK hn.ne' hκ hb
  have hs : κ / K - 1 < 0 := by rw [sub_neg, div_lt_one (by linarith)]; exact hκK
  have hC : 0 < K ^ (κ / n * (1 - 1 / K)) / I := div_pos (rpow_pos_of_pos (by linarith) _) hI
  have h := Tendsto.atTop_mul_pos hC (tendsto_rpow_neg_nhdsGT_zero hs)
    (tendsto_explicit_rest (κ := κ) (b := b) hK hn I)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [stationaryDensity_inducibleRegulation (by linarith) hn.ne' hx]
  ring

private theorem stationaryDensity_inducible_tendsto_zero (hK : 1 < K) (hn : 0 < n) (hκ : 0 < κ)
    (hb : 0 < b) (hκK : K < κ) :
    Tendsto (stationaryDensity (inducibleRegulation K n) κ b) (𝓝[>] 0) (𝓝 0) := by
  set I := ∫ y in Ioi 0, rexp (-y / b) * y ^ (κ / K - 1) * (K + y ^ n) ^ (κ / n * (1 - 1 / K))
  have hI := integral_explicit_pos (n := n) hK hn.ne' hκ hb
  have hs : 0 < κ / K - 1 := by rw [sub_pos, one_lt_div (by linarith)]; exact hκK
  have hpow : Tendsto (fun x : ℝ => x ^ (κ / K - 1)) (𝓝[>] 0) (𝓝 0) := by
    have := (continuousAt_rpow_const 0 (κ / K - 1) (Or.inr hs.le)).tendsto
    rw [zero_rpow hs.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := hpow.mul (tendsto_explicit_rest (κ := κ) (b := b) hK hn I)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [stationaryDensity_inducibleRegulation (by linarith) hn.ne' hx]
  ring

private lemma exists_root_right (hK : 1 < K) (hb : 0 < b) {x₂ : ℝ} (hx2 : 0 < x₂)
    (hlo : burstLevel K n b x₂ < κ) :
    ∃ r ∈ Ioi x₂, burstLevel K n b r = κ := by
  set X := max (x₂ + 1) (b * κ) with hXdef
  have hX : x₂ < X := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hBX : κ < burstLevel K n b X := by
    have h1 := lt_burstLevel (n := n) hK hb (hx2.trans hX)
    have h2 : κ ≤ X / b := by rw [le_div_iff₀ hb, mul_comm]; exact le_max_right _ _
    linarith
  obtain ⟨r, hr, hBr⟩ := intermediate_value_Icc hX.le
    ((continuousOn_burstLevel hb).mono fun y hy => hx2.trans_le hy.1) ⟨hlo.le, hBX.le⟩
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, hBr⟩
  rintro rfl
  linarith

private lemma exists_root_mid {x₁ x₂ : ℝ} (hb : 0 < b) (h0 : 0 < x₁) (h12 : x₁ < x₂)
    (hlo : burstLevel K n b x₂ < κ) (hhi : κ < burstLevel K n b x₁) :
    ∃ r ∈ Ioo x₁ x₂, burstLevel K n b r = κ := by
  obtain ⟨r, hr, hBr⟩ := intermediate_value_Icc' h12.le
    ((continuousOn_burstLevel hb).mono fun y hy => h0.trans_le hy.1) ⟨hlo.le, hhi.le⟩
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hBr⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private theorem bimodal_type_one (hK : 1 < K) (hb : 0 < b) (hn : 0 < n) (hκ : 0 < κ) {x₁ x₂ : ℝ}
    (h0 : 0 < x₁) (h12 : x₁ < x₂) (hroots : ∀ x > 0, tangency K n b x = 0 ↔ x = x₁ ∨ x = x₂)
    (hlo : burstLevel K n b x₂ < κ) (hhi : κ < K) :
    Tendsto (stationaryDensity (inducibleRegulation K n) κ b) (𝓝[>] 0) atTop ∧
      ∃ r, 0 < r ∧ ∀ x > 0,
        (IsLocalMax (stationaryDensity (inducibleRegulation K n) κ b) x ↔ x = r) := by
  have hx2 : 0 < x₂ := h0.trans h12
  obtain ⟨hm1, hm3, hmid⟩ := burstLevel_shape hK hb hn h0 h12 hroots
  have hKx1 : K < burstLevel K n b x₁ := K_le_burstLevel hb hn hm1 ⟨h0, le_rfl⟩
  have ha := hmid (by linarith)
  obtain ⟨r₂, hr₂, hBr₂⟩ := exists_root_mid hb h0 h12 hlo (by linarith)
  obtain ⟨r₃, hr₃, hBr₃⟩ := exists_root_right hK hb hx2 hlo
  have hr₃2 : x₂ < r₃ := hr₃
  have S1 : ∀ x ∈ Ioo 0 r₂, κ < burstLevel K n b x := by
    intro x hx
    rcases le_or_gt x x₁ with h | h
    · linarith [K_le_burstLevel hb hn hm1 ⟨hx.1, h⟩]
    · have := ha ⟨h.le, (hx.2.trans hr₂.2).le⟩ ⟨hr₂.1.le, hr₂.2.le⟩ hx.2
      linarith
  have S2 : ∀ x ∈ Ioo r₂ r₃, burstLevel K n b x < κ := by
    intro x hx
    rcases le_or_gt x x₂ with h | h
    · have := ha ⟨hr₂.1.le, hr₂.2.le⟩ ⟨(hr₂.1.trans hx.1).le, h⟩ hx.1
      linarith
    · have := hm3 (mem_Ici.mpr h.le) (mem_Ici.mpr hr₃2.le) hx.2
      linarith
  have S3 : ∀ x ∈ Ioi r₃, κ < burstLevel K n b x := by
    intro x hx
    have := hm3 (mem_Ici.mpr hr₃2.le) (mem_Ici.mpr (hr₃2.trans hx).le) hx
    linarith
  have hr₂pos : 0 < r₂ := h0.trans hr₂.1
  have h23 : r₂ < r₃ := hr₂.2.trans hr₃2
  have hr₃pos : 0 < r₃ := hr₂pos.trans h23
  have hu_mono := strictMonoOn_sd (n := n) hK hκ hb hr₂pos S2
  have hu_anti := strictAntiOn_sd (n := n) (q := r₃ + 1) hK hκ hb hr₃pos fun x hx => S3 x hx.1
  refine ⟨stationaryDensity_inducible_tendsto_top hK hn hκ hb hhi, r₃, hr₃pos,
    fun x hx => ⟨fun hmax => ?_, ?_⟩⟩
  · have hBx := burstLevel_eq_of_isLocalMax hK hκ hb hx hmax
    rcases lt_trichotomy x r₂ with h | h | h
    · exact absurd hBx (ne_of_gt (S1 x ⟨hx, h⟩))
    · rw [h] at hmax
      exact absurd hmax (not_isLocalMax_of_strictMonoOn h23 hu_mono)
    · rcases lt_trichotomy x r₃ with h' | h' | h'
      · exact absurd hBx (ne_of_lt (S2 x ⟨h, h'⟩))
      · exact h'
      · exact absurd hBx (ne_of_gt (S3 x h'))
  · rintro rfl
    exact isLocalMax_of_mono_anti h23 (by linarith) (hu_mono.monotoneOn.mono Ioc_subset_Icc_self)
      (hu_anti.antitoneOn.mono Ico_subset_Icc_self)

private theorem bimodal_type_two (hK : 1 < K) (hb : 0 < b) (hn : 0 < n) (hκ : 0 < κ) {x₁ x₂ : ℝ}
    (h0 : 0 < x₁) (h12 : x₁ < x₂) (hroots : ∀ x > 0, tangency K n b x = 0 ↔ x = x₁ ∨ x = x₂)
    (hlo : burstLevel K n b x₂ < κ) (hhi : κ < burstLevel K n b x₁) (hKκ : K < κ) :
    Tendsto (stationaryDensity (inducibleRegulation K n) κ b) (𝓝[>] 0) (𝓝 0) ∧
      ∃ r₁ r₃, 0 < r₁ ∧ r₁ < r₃ ∧ ∀ x > 0,
        (IsLocalMax (stationaryDensity (inducibleRegulation K n) κ b) x ↔ x = r₁ ∨ x = r₃) := by
  have hx2 : 0 < x₂ := h0.trans h12
  obtain ⟨hm1, hm3, hmid⟩ := burstLevel_shape hK hb hn h0 h12 hroots
  have ha := hmid (hlo.trans hhi)
  -- the first root, in `(0, x₁)`
  have hev : ∀ᶠ y in 𝓝[>] (0:ℝ), burstLevel K n b y < κ ∧ y ∈ Ioo 0 x₁ :=
    ((tendsto_burstLevel_zero hb hn).eventually (gt_mem_nhds hKκ)).and (Ioo_mem_nhdsGT h0)
  obtain ⟨a, ha1, ha2⟩ := hev.exists
  obtain ⟨r₁, hr₁, hBr₁⟩ := intermediate_value_Icc ha2.2.le
    ((continuousOn_burstLevel hb).mono fun y hy => ha2.1.trans_le hy.1) ⟨ha1.le, hhi.le⟩
  have hr₁pos : 0 < r₁ := ha2.1.trans_le hr₁.1
  have hr₁1 : r₁ < x₁ := lt_of_le_of_ne hr₁.2 (by rintro rfl; linarith)
  obtain ⟨r₂, hr₂, hBr₂⟩ := exists_root_mid hb h0 h12 hlo hhi
  obtain ⟨r₃, hr₃, hBr₃⟩ := exists_root_right hK hb hx2 hlo
  have hr₃2 : x₂ < r₃ := hr₃
  have T1 : ∀ x ∈ Ioo 0 r₁, burstLevel K n b x < κ := by
    intro x hx
    have := hm1 ⟨hx.1, (hx.2.trans hr₁1).le⟩ ⟨hr₁pos, hr₁1.le⟩ hx.2
    linarith
  have T2 : ∀ x ∈ Ioo r₁ r₂, κ < burstLevel K n b x := by
    intro x hx
    rcases le_or_gt x x₁ with h | h
    · have := hm1 ⟨hr₁pos, hr₁1.le⟩ ⟨hr₁pos.trans hx.1, h⟩ hx.1
      linarith
    · have := ha ⟨h.le, (hx.2.trans hr₂.2).le⟩ ⟨hr₂.1.le, hr₂.2.le⟩ hx.2
      linarith
  have T3 : ∀ x ∈ Ioo r₂ r₃, burstLevel K n b x < κ := by
    intro x hx
    rcases le_or_gt x x₂ with h | h
    · have := ha ⟨hr₂.1.le, hr₂.2.le⟩ ⟨(hr₂.1.trans hx.1).le, h⟩ hx.1
      linarith
    · have := hm3 (mem_Ici.mpr h.le) (mem_Ici.mpr hr₃2.le) hx.2
      linarith
  have T4 : ∀ x ∈ Ioi r₃, κ < burstLevel K n b x := by
    intro x hx
    have := hm3 (mem_Ici.mpr hr₃2.le) (mem_Ici.mpr (hr₃2.trans hx).le) hx
    linarith
  have h12' : r₁ < r₂ := hr₁1.trans hr₂.1
  have hr₂pos : 0 < r₂ := hr₁pos.trans h12'
  have h23 : r₂ < r₃ := hr₂.2.trans hr₃2
  have hr₃pos : 0 < r₃ := hr₂pos.trans h23
  have hu1 := strictMonoOn_sd (n := n) (p := r₁ / 2) (q := r₁) hK hκ hb (by linarith)
    fun x hx => T1 x ⟨by linarith [hx.1], hx.2⟩
  have hu2 := strictAntiOn_sd (n := n) hK hκ hb hr₁pos T2
  have hu3 := strictMonoOn_sd (n := n) hK hκ hb hr₂pos T3
  have hu4 := strictAntiOn_sd (n := n) (q := r₃ + 1) hK hκ hb hr₃pos fun x hx => T4 x hx.1
  refine ⟨stationaryDensity_inducible_tendsto_zero hK hn hκ hb hKκ, r₁, r₃, hr₁pos,
    h12'.trans h23, fun x hx => ⟨fun hmax => ?_, ?_⟩⟩
  · have hBx := burstLevel_eq_of_isLocalMax hK hκ hb hx hmax
    rcases lt_trichotomy x r₁ with h | h | h
    · exact absurd hBx (ne_of_lt (T1 x ⟨hx, h⟩))
    · exact Or.inl h
    · rcases lt_trichotomy x r₂ with h' | h' | h'
      · exact absurd hBx (ne_of_gt (T2 x ⟨h, h'⟩))
      · rw [h'] at hmax
        exact absurd hmax (not_isLocalMax_of_strictMonoOn h23 hu3)
      · rcases lt_trichotomy x r₃ with h'' | h'' | h''
        · exact absurd hBx (ne_of_lt (T3 x ⟨h', h''⟩))
        · exact Or.inr h''
        · exact absurd hBx (ne_of_gt (T4 x h''))
  · rintro (rfl | rfl)
    · exact isLocalMax_of_mono_anti (by linarith) h12' (hu1.monotoneOn.mono Ioc_subset_Icc_self)
        (hu2.antitoneOn.mono Ico_subset_Icc_self)
    · exact isLocalMax_of_mono_anti h23 (by linarith) (hu3.monotoneOn.mono Ioc_subset_Icc_self)
        (hu4.antitoneOn.mono Ico_subset_Icc_self)

private lemma tangency_ten_four_one (x : ℝ) :
    tangency 10 4 1 x = x ^ 8 - 25 * x ^ 4 - 36 * x ^ 3 + 10 := by
  unfold tangency
  have h8 : x ^ ((2:ℝ) * 4) = x ^ 8 := by
    rw [show (2:ℝ) * 4 = ((8:ℕ):ℝ) by norm_num, rpow_natCast]
  have h4 : x ^ (4:ℝ) = x ^ 4 := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, rpow_natCast]
  have h3 : x ^ ((4:ℝ) - 1) = x ^ 3 := by
    rw [show (4:ℝ) - 1 = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
  rw [h8, h4, h3]
  norm_num

private lemma burstLevel_ten_four_one (x : ℝ) :
    burstLevel 10 4 1 x = (x + 1) * (10 + x ^ 4) / (1 + x ^ 4) := by
  unfold burstLevel
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, rpow_natCast]
  ring

private lemma hasDerivAt_numP (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ 8 - 25 * y ^ 4 - 36 * y ^ 3 + 10)
      (8 * x ^ 7 - 100 * x ^ 3 - 108 * x ^ 2) x := by
  have h := (((hasDerivAt_pow 8 x).sub ((hasDerivAt_pow 4 x).const_mul 25)).sub
    ((hasDerivAt_pow 3 x).const_mul 36)).add_const 10
  convert h using 1
  push_cast
  ring

private lemma numP_strictAntiOn :
    StrictAntiOn (fun y : ℝ => y ^ 8 - 25 * y ^ 4 - 36 * y ^ 3 + 10) (Icc 0 (19 / 10)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_numP x).deriv]
  obtain ⟨h0, h1⟩ := hx
  have hx4 : x ^ 4 ≤ (19 / 10) ^ 4 := pow_le_pow_left₀ h0.le h1.le 4
  have hq : 8 * x ^ 5 - 100 * x - 108 < 0 := by nlinarith [pow_pos h0 4]
  have : 8 * x ^ 7 - 100 * x ^ 3 - 108 * x ^ 2 = x ^ 2 * (8 * x ^ 5 - 100 * x - 108) := by ring
  rw [this]
  exact mul_neg_of_pos_of_neg (by positivity) hq

private lemma numP_strictMonoOn :
    StrictMonoOn (fun y : ℝ => y ^ 8 - 25 * y ^ 4 - 36 * y ^ 3 + 10) (Ici (21 / 10)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop) ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_numP x).deriv]
  have h0 : (21 / 10 : ℝ) < x := hx
  have hx0 : 0 < x := by linarith
  have hx4 : (21 / 10) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) h0.le 4
  have hq : 0 < 8 * x ^ 5 - 100 * x - 108 := by nlinarith [pow_pos hx0 4]
  have : 8 * x ^ 7 - 100 * x ^ 3 - 108 * x ^ 2 = x ^ 2 * (8 * x ^ 5 - 100 * x - 108) := by ring
  rw [this]
  exact mul_pos (by positivity) hq

private lemma numP_neg {x : ℝ} (h1 : 19 / 10 ≤ x) (h2 : x ≤ 21 / 10) :
    x ^ 8 - 25 * x ^ 4 - 36 * x ^ 3 + 10 < 0 := by
  have hx0 : 0 ≤ x := by linarith
  have e8 : x ^ 8 ≤ (21 / 10) ^ 8 := pow_le_pow_left₀ hx0 h2 8
  have e4 : (19 / 10) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  have e3 : (19 / 10) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  nlinarith

private lemma numeric_roots :
    ∃ xm xp : ℝ, xm ∈ Ioo (58285 / 100000) (58286 / 100000) ∧
      xp ∈ Ioo (250120 / 100000) (250121 / 100000) ∧
      ∀ x > 0, x ^ 8 - 25 * x ^ 4 - 36 * x ^ 3 + 10 = 0 ↔ x = xm ∨ x = xp := by
  set p : ℝ → ℝ := fun y => y ^ 8 - 25 * y ^ 4 - 36 * y ^ 3 + 10 with hp
  have hc : Continuous p := by fun_prop
  obtain ⟨xm, hxm, hpm⟩ : ∃ xm ∈ Ioo (58285 / 100000 : ℝ) (58286 / 100000), p xm = 0 :=
    intermediate_value_Ioo' (by norm_num) hc.continuousOn ⟨by norm_num [hp], by norm_num [hp]⟩
  obtain ⟨xp, hxp, hpp⟩ : ∃ xp ∈ Ioo (250120 / 100000 : ℝ) (250121 / 100000), p xp = 0 :=
    intermediate_value_Ioo (by norm_num) hc.continuousOn ⟨by norm_num [hp], by norm_num [hp]⟩
  refine ⟨xm, xp, hxm, hxp, fun x hx => ⟨fun h => ?_, ?_⟩⟩
  · have hpx : p x = 0 := h
    rcases le_or_gt x (19 / 10) with h1 | h1
    · left
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := numP_strictAntiOn ⟨hx.le, h1⟩ ⟨by linarith [hxm.1], by linarith [hxm.2]⟩ hlt
        simp only [hp] at hpx hpm this
        linarith
      · have := numP_strictAntiOn ⟨by linarith [hxm.1], by linarith [hxm.2]⟩ ⟨hx.le, h1⟩ hlt
        simp only [hp] at hpx hpm this
        linarith
    · rcases le_or_gt x (21 / 10) with h2 | h2
      · exact absurd h (ne_of_lt (numP_neg h1.le h2))
      · right
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := numP_strictMonoOn (mem_Ici.mpr h2.le) (mem_Ici.mpr (by linarith [hxp.1])) hlt
          simp only [hp] at hpx hpp this
          linarith
        · have := numP_strictMonoOn (mem_Ici.mpr (by linarith [hxp.1])) (mem_Ici.mpr h2.le) hlt
          simp only [hp] at hpx hpp this
          linarith
  · rintro (rfl | rfl)
    · exact hpm
    · exact hpp

private lemma burstLevel_bounds_aux {a c x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxc : x ≤ c) :
    (a + 1) * (10 + a ^ 4) / (1 + c ^ 4) ≤ (x + 1) * (10 + x ^ 4) / (1 + x ^ 4) ∧
      (x + 1) * (10 + x ^ 4) / (1 + x ^ 4) ≤ (c + 1) * (10 + c ^ 4) / (1 + a ^ 4) := by
  have hx0 : 0 ≤ x := ha.trans hax
  have h4a : a ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ ha hax 4
  have h4c : x ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ hx0 hxc 4
  have hc0 : 0 ≤ c := hx0.trans hxc
  constructor
  · exact div_le_div₀ (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)) (by positivity)
      (by linarith)
  · exact div_le_div₀ (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)) (by positivity)
      (by linarith)

private lemma numeric_claim :
    ∃ xm xp : ℝ, 0 < xm ∧ xm < xp ∧ (∀ x > 0, tangency 10 4 1 x = 0 ↔ x = xm ∨ x = xp) ∧
      |burstLevel 10 4 1 xp - 4.29| < 0.005 ∧ |burstLevel 10 4 1 xm - 14.35| < 0.005 := by
  obtain ⟨xm, xp, hxm, hxp, hroots⟩ := numeric_roots
  refine ⟨xm, xp, by linarith [hxm.1], by linarith [hxm.2, hxp.1], fun x hx => ?_, ?_, ?_⟩
  · rw [tangency_ten_four_one]; exact hroots x hx
  · rw [burstLevel_ten_four_one, abs_sub_lt_iff]
    obtain ⟨h1, h2⟩ := burstLevel_bounds_aux (by norm_num) hxp.1.le hxp.2.le
    constructor
    · have : (250121 / 100000 + 1) * (10 + (250121 / 100000 : ℝ) ^ 4) /
          (1 + (250120 / 100000) ^ 4) < 4.29 + 0.005 := by norm_num
      linarith
    · have : (4.29 : ℝ) - 0.005 < (250120 / 100000 + 1) * (10 + (250120 / 100000 : ℝ) ^ 4) /
          (1 + (250121 / 100000) ^ 4) := by norm_num
      linarith
  · rw [burstLevel_ten_four_one, abs_sub_lt_iff]
    obtain ⟨h1, h2⟩ := burstLevel_bounds_aux (by norm_num) hxm.1.le hxm.2.le
    constructor
    · have : (58286 / 100000 + 1) * (10 + (58286 / 100000 : ℝ) ^ 4) /
          (1 + (58285 / 100000) ^ 4) < 14.35 + 0.005 := by norm_num
      linarith
    · have : (14.35 : ℝ) - 0.005 < (58285 / 100000 + 1) * (10 + (58285 / 100000 : ℝ) ^ 4) /
          (1 + (58286 / 100000) ^ 4) := by norm_num
      linarith

end Bimodality

section API

-- Unfolds `stationaryDensity` at a positive point.
theorem stationaryDensity_of_pos {x : ℝ} (hx : 0 < x) :
    stationaryDensity f κ b x = x⁻¹ * rexp (-x / b) * rexp (κ * ∫ y in (1 : ℝ)..x, f y / y) /
      ∫ y in Ioi 0, (if 0 < y then y⁻¹ * rexp (-y / b) * rexp (κ * ∫ z in (1 : ℝ)..y, f z / z)
        else 0) := by
  rw [stationaryDensity_of_pos' hx]
  rfl

-- Unfolds `stationaryDensity` at a nonpositive point.
theorem stationaryDensity_of_nonpos {x : ℝ} (hx : x ≤ 0) : stationaryDensity f κ b x = 0 := by
  simp [stationaryDensity, profile, not_lt.mpr hx]

-- Unfolds `inducibleRegulation`.
theorem inducibleRegulation_apply (K n x : ℝ) :
    inducibleRegulation K n x = (1 + x ^ n) / (K + x ^ n) := by
  rw [inducibleRegulation]

-- Unfolds `IsBurstStationary`.
theorem isBurstStationary_iff {u : ℝ → ℝ} :
    IsBurstStationary f κ b u ↔ ∀ x > 0, HasDerivAt (fun y => y * u y)
      (κ * f x * u x - κ * ∫ y in (0 : ℝ)..x, f y * u y * (b⁻¹ * rexp (-(x - y) / b))) x := by
  rw [IsBurstStationary]

-- Unfolds `degradationCurrent`.
theorem degradationCurrent_apply (γ κd σ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    degradationCurrent f γ κd σ u x =
      (γ * κd * f x - γ * x) * u x - σ ^ 2 / 2 * deriv (fun y => y * u y) x := by
  rw [degradationCurrent]

-- Unfolds `IsReflectingStationary`.
theorem isReflectingStationary_iff (γ κd σ : ℝ) (u : ℝ → ℝ) :
    IsReflectingStationary f γ κd σ u ↔
      (∀ x > 0, DifferentiableAt ℝ (fun y => y * u y) x) ∧
      (∀ x > 0, HasDerivAt (degradationCurrent f γ κd σ u) 0 x) ∧
      Tendsto (degradationCurrent f γ κd σ u) (𝓝[>] 0) (𝓝 0) := by
  rw [IsReflectingStationary]

end API

private lemma burstLevel_eq {K n b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    burstLevel K n b x = (x + b) / b * ((K + x ^ n) / (1 + x ^ n)) := by
  have : 0 < x ^ n := rpow_pos_of_pos hx n
  rw [burstLevel]
  field_simp

/-- **Stationary densities of the noisy operon models.** Let $f$ be continuous on $(0, \infty)$
with $f(y) \ge m$ for $0 < y \le 1$, for some $m > 0$, and $|f(y)| \le M$ for $y > 0$, for some
$M$. For real $\kappa, b$ let
$u_{\kappa,b}(x) = C x^{-1} e^{-x/b} \exp\big(\kappa \int_1^x f(y)/y \, dy\big)$ for $x > 0$ and
$u_{\kappa,b}(x) = 0$ for $x \le 0$, where $C$ is the reciprocal of the integral of the rest over
$(0, \infty)$. Integrals of non-integrable functions are read as $0$.

1. Bursting. A function $u$ solves the stationary bursting equation if, at every $x > 0$,
   $y \mapsto y\,u(y)$ has derivative
   $\kappa_b f(x) u(x) - \kappa_b \int_0^x f(y) u(y)\, b^{-1} e^{-(x-y)/b}\,dy$. For
   $\kappa_b > 0$ and $b > 0$, $u_{\kappa_b,b}$ is nonnegative, integrable on $(0, \infty)$ with
   integral $1$, and solves this equation, and every function integrable on $(0, \infty)$ with
   integral $1$ that solves it equals $u_{\kappa_b,b}$ on $(0, \infty)$.
2. Degradation noise. A function $u$ is stationary for the Fokker–Planck equation of
   $dx = \gamma[\kappa_d f(x) - x]\,dt + \sigma\sqrt{x}\,dw$ with a reflecting boundary at $0$
   if $y \mapsto y\,u(y)$ is differentiable at every $x > 0$ and the probability current
   $J(x) = (\gamma\kappa_d f(x) - \gamma x)\,u(x) - \frac{\sigma^2}{2}\frac{d}{dx}\big(x\,u(x)\big)$
   has derivative $0$ at every $x > 0$ and tends to $0$ as $x \to 0^+$. For $\gamma > 0$,
   $\kappa_d > 0$ and $\sigma \ne 0$, let $\kappa_e = 2\gamma\kappa_d/\sigma^2$ and
   $b_w = \sigma^2/(2\gamma)$. Then $u_{\kappa_e,b_w}$, the density of item 1 with
   $\kappa_b = \kappa_e$ and $b = b_w$, is nonnegative, integrable on $(0, \infty)$ with
   integral $1$, and stationary in this sense, and every function with integral $1$ over
   $(0, \infty)$ that is stationary in this sense equals $u_{\kappa_e,b_w}$ on $(0, \infty)$.
3. Inducible operon. Let $f(x) = (1 + x^n)/(K + x^n)$ with real powers, and let
   $\theta = (\kappa_b/n)(1 - 1/K)$. For $K > 0$, $n \ne 0$, real $\kappa_b$ and $b$ (with a
   quotient by $0$ read as $0$) and every $x > 0$, $u_{\kappa_b,b}(x)$ equals
   $e^{-x/b} x^{\kappa_b/K - 1}(K + x^n)^\theta$ divided by
   $\int_0^\infty e^{-y/b} y^{\kappa_b/K - 1}(K + y^n)^\theta\,dy$. For every real $n$ and
   $K > 1$, $\kappa_b > 0$ and $b > 0$, the derivative of $u_{\kappa_b,b}$ at $x > 0$ vanishes
   exactly when $\frac{1}{\kappa_b}\big(\frac{x}{b} + 1\big) = \frac{1 + x^n}{K + x^n}$.
4. Bimodality. Keep this $f$, let $K > 1$, $n > 0$, $b > 0$ and $\kappa_b > 0$, and suppose that
   $0 < x_- < x_+$ are the only positive zeros of
   $P(x) = x^{2n} - (K - 1)\big(n - \frac{K + 1}{K - 1}\big)x^n - nb(K - 1)x^{n - 1} + K$. Let
   $\kappa_{b\pm} = \frac{x_\mp + b}{b} \cdot \frac{K + x_\mp^n}{1 + x_\mp^n}$. If
   $\kappa_{b-} < \kappa_b < K$, then $u_{\kappa_b,b}(x) \to \infty$ as $x \to 0^+$ and
   $u_{\kappa_b,b}$ has exactly one local maximum in $(0, \infty)$. If
   $\kappa_{b-} < \kappa_b < \kappa_{b+}$ and $K < \kappa_b$, then $u_{\kappa_b,b}(x) \to 0$ as
   $x \to 0^+$ and $u_{\kappa_b,b}$ has exactly two local maxima in $(0, \infty)$.
5. Example. For $n = 4$, $K = 10$ and $b = 1$, $P$ has exactly two positive zeros
   $x_- < x_+$, and $|\kappa_{b-} - 4.29| < 0.005$ and $|\kappa_{b+} - 14.35| < 0.005$.

Items 3 and 4 hold for every $\kappa_b$ and $b$ in their ranges, among them $\kappa_b = \kappa_e$
and $b = b_w$ of item 2.

The hypotheses on $f$ hold for the source's inducible and repressible regulation functions
$(1 + x^n)/(\Lambda + \Delta x^n)$ with $\Lambda, \Delta > 0$, whose values at $x > 0$ lie
between $\min(1/\Lambda, 1/\Delta)$ and $\max(1/\Lambda, 1/\Delta)$.

Source: [M. C. Mackey, M. Tyran-Kamińska and R. Yvinec, *Molecular distributions in gene
regulatory dynamics* (§4.1, (34), Theorem 3; §4.2.2, (36), (37); §4.2.3, (38), (41), (42), the
classification of the stationary density, items 3 and 4, and the values in the caption of
Figure 5; §5.1–5.2, (47), (48), Theorem 4 and Remark 9)][mackey2010molecular], which states
Theorems 3 and 4, (36) and (37) for the regulation functions of (10), and (38), (41), (42) and
the classification for the inducible operon with $\theta > 0$ and $\kappa_b > 1$. The general
hypotheses on $f$, the parameter ranges of items 3 and 4, real exponents $n$ and the count of
zeros in item 5 are derived here, and the solution classes of items 1 and 2 are chosen here. -/
theorem stationaryDensity_operon :
    (∀ (f : ℝ → ℝ) (m M κ b : ℝ), ContinuousOn f (Ioi 0) → 0 < m →
      (∀ y ∈ Ioc (0 : ℝ) 1, m ≤ f y) → (∀ y > 0, |f y| ≤ M) → 0 < κ → 0 < b →
      (∀ x, 0 ≤ stationaryDensity f κ b x) ∧ IntegrableOn (stationaryDensity f κ b) (Ioi 0) ∧
        ∫ x in Ioi 0, stationaryDensity f κ b x = 1 ∧
        IsBurstStationary f κ b (stationaryDensity f κ b) ∧
        ∀ u : ℝ → ℝ, IntegrableOn u (Ioi 0) → ∫ x in Ioi 0, u x = 1 →
          IsBurstStationary f κ b u → EqOn u (stationaryDensity f κ b) (Ioi 0)) ∧
    (∀ (f : ℝ → ℝ) (m M γ κd σ : ℝ), ContinuousOn f (Ioi 0) → 0 < m →
      (∀ y ∈ Ioc (0 : ℝ) 1, m ≤ f y) → (∀ y > 0, |f y| ≤ M) → 0 < γ → 0 < κd → σ ≠ 0 →
      (∀ x, 0 ≤ stationaryDensity f (2 * γ * κd / σ ^ 2) (σ ^ 2 / (2 * γ)) x) ∧
        IntegrableOn (stationaryDensity f (2 * γ * κd / σ ^ 2) (σ ^ 2 / (2 * γ))) (Ioi 0) ∧
        ∫ x in Ioi 0, stationaryDensity f (2 * γ * κd / σ ^ 2) (σ ^ 2 / (2 * γ)) x = 1 ∧
        IsReflectingStationary f γ κd σ
          (stationaryDensity f (2 * γ * κd / σ ^ 2) (σ ^ 2 / (2 * γ))) ∧
        ∀ u : ℝ → ℝ, ∫ x in Ioi 0, u x = 1 → IsReflectingStationary f γ κd σ u →
          EqOn u (stationaryDensity f (2 * γ * κd / σ ^ 2) (σ ^ 2 / (2 * γ))) (Ioi 0)) ∧
    (∀ K n κ b : ℝ, 0 < K → n ≠ 0 → ∀ x > 0,
      stationaryDensity (inducibleRegulation K n) κ b x =
        rexp (-x / b) * x ^ (κ / K - 1) * (K + x ^ n) ^ (κ / n * (1 - 1 / K)) /
          ∫ y in Ioi 0, rexp (-y / b) * y ^ (κ / K - 1) * (K + y ^ n) ^ (κ / n * (1 - 1 / K))) ∧
    (∀ K n κ b : ℝ, 1 < K → 0 < κ → 0 < b → ∀ x > 0,
      (deriv (stationaryDensity (inducibleRegulation K n) κ b) x = 0 ↔
        1 / κ * (x / b + 1) = (1 + x ^ n) / (K + x ^ n))) ∧
    (∀ K n b κ xm xp : ℝ, 1 < K → 0 < n → 0 < b → 0 < κ → 0 < xm → xm < xp →
      (∀ x > 0, x ^ (2 * n) - (K - 1) * (n - (K + 1) / (K - 1)) * x ^ n -
        n * b * (K - 1) * x ^ (n - 1) + K = 0 ↔ x = xm ∨ x = xp) →
      ((xp + b) / b * ((K + xp ^ n) / (1 + xp ^ n)) < κ → κ < K →
        Tendsto (stationaryDensity (inducibleRegulation K n) κ b) (𝓝[>] 0) atTop ∧
          ∃ r, 0 < r ∧ ∀ x > 0,
            (IsLocalMax (stationaryDensity (inducibleRegulation K n) κ b) x ↔ x = r)) ∧
      ((xp + b) / b * ((K + xp ^ n) / (1 + xp ^ n)) < κ →
        κ < (xm + b) / b * ((K + xm ^ n) / (1 + xm ^ n)) → K < κ →
        Tendsto (stationaryDensity (inducibleRegulation K n) κ b) (𝓝[>] 0) (𝓝 0) ∧
          ∃ r₁ r₃, 0 < r₁ ∧ r₁ < r₃ ∧ ∀ x > 0,
            (IsLocalMax (stationaryDensity (inducibleRegulation K n) κ b) x ↔
              x = r₁ ∨ x = r₃))) ∧
    (∀ K n b : ℝ, K = 10 → n = 4 → b = 1 → ∃ xm xp : ℝ, 0 < xm ∧ xm < xp ∧
      (∀ x > 0, x ^ (2 * n) - (K - 1) * (n - (K + 1) / (K - 1)) * x ^ n -
        n * b * (K - 1) * x ^ (n - 1) + K = 0 ↔ x = xm ∨ x = xp) ∧
      |(xp + b) / b * ((K + xp ^ n) / (1 + xp ^ n)) - 4.29| < 0.005 ∧
      |(xm + b) / b * ((K + xm ^ n) / (1 + xm ^ n)) - 14.35| < 0.005) := by
  refine ⟨fun f m M κ b hf hm hfm hfM hκ hb => ⟨stationaryDensity_nonneg,
      integrableOn_stationaryDensity hf hm hfm hfM hκ hb,
      integral_stationaryDensity hf hm hfm hfM hκ hb,
      isBurstStationary_stationaryDensity hf hm hfm hfM hκ hb,
      fun u hu hu1 hst => eqOn_stationaryDensity_of_isBurstStationary hf hm hfm hfM hκ hb hu hu1
        hst⟩,
    fun f m M γ κd σ hf hm hfm hfM hγ hκd hσ => ?_,
    fun K n κ b hK hn x hx => stationaryDensity_inducibleRegulation hK hn hx,
    fun K n κ b hK hκ hb x hx => ?_,
    fun K n b κ xm xp hK hn hb hκ h0 h12 hroots => ?_, fun K n b hK hn hb => ?_⟩
  · have hσ2 : 0 < σ ^ 2 := by positivity
    have hκe : 0 < 2 * γ * κd / σ ^ 2 := by positivity
    have hbw : 0 < σ ^ 2 / (2 * γ) := by positivity
    exact ⟨stationaryDensity_nonneg, integrableOn_stationaryDensity hf hm hfm hfM hκe hbw,
      integral_stationaryDensity hf hm hfm hfM hκe hbw,
      isReflectingStationary_stationaryDensity hf hσ,
      fun u hu1 hst => eqOn_stationaryDensity_of_isReflectingStationary hf hm hfm hfM hγ hκd hσ
        hu1 hst⟩
  · obtain ⟨hf, hfm, hfM⟩ := inducible_hyps (n := n) hK
    rw [deriv_stationaryDensity_eq_zero_iff hf (inv_pos.mpr (by linarith)) hfm hfM hκ hb hx,
      inducibleRegulation_apply]
  · have hroots' : ∀ x > 0, tangency K n b x = 0 ↔ x = xm ∨ x = xp := hroots
    have hxp : 0 < xp := h0.trans h12
    rw [← burstLevel_eq hb hxp, ← burstLevel_eq hb h0]
    exact ⟨fun hlo hhi => bimodal_type_one hK hb hn hκ h0 h12 hroots' hlo hhi,
      fun hlo hhi hKκ => bimodal_type_two hK hb hn hκ h0 h12 hroots' hlo hhi hKκ⟩
  · subst hK hn hb
    obtain ⟨xm, xp, h0, h12, hroots, hm, hp⟩ := numeric_claim
    refine ⟨xm, xp, h0, h12, hroots, ?_, ?_⟩
    · rwa [← burstLevel_eq one_pos (h0.trans h12)]
    · rwa [← burstLevel_eq one_pos h0]

end Domains.Biology.SystemsBiology.OperonStationaryDensity
