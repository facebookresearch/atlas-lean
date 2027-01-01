/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gaussian solutions of a nonlocal quadratic reaction-diffusion equation -/

namespace WantedExt.Biology.GaussianPhenotypeLogisticWanted

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/- The two affine functions of the decaying exponential squared are denoted by `p` and
`q`. Their coupled linear equations simplify the quotient derivatives. -/
private lemma shape_derivatives {s t : ℝ} (hs : 0 < s) (φ c : ℝ) {p q r : ℝ → ℝ}
    (hp : 0 < p t) (hq : 0 < q t)
    (dp : HasDerivAt p (2 * s * (q t - p t)) t)
    (dq : HasDerivAt q (2 * s * (p t - q t)) t)
    (dr : HasDerivAt r (-(2 * s) * r t) t) :
    HasDerivAt (fun x ↦ p x / q x / s) (2 * (1 - s ^ 2 * (p t / q t / s) ^ 2)) t ∧
    HasDerivAt (fun x ↦ φ + c * r x / p x)
      (2 / (p t / q t / s) * (φ - (φ + c * r t / p t))) t := by
  constructor
  · apply ((dp.fun_div dq hq.ne').div_const s).congr_deriv
    field_simp
    ring
  · apply (((dr.const_mul c).fun_div dp hp.ne').const_add φ).congr_deriv
    field_simp
    ring

private lemma exists_shape {s v₀ : ℝ} (hs : 0 < s) (hv₀ : 0 < v₀) (φ m₀ : ℝ) :
    ∃ v m : ℝ → ℝ, v 0 = v₀ ∧ m 0 = m₀ ∧
      (∀ t ≥ 0, 0 < v t ∧ HasDerivAt v (2 * (1 - s ^ 2 * (v t) ^ 2)) t ∧
        HasDerivAt m (2 / v t * (φ - m t)) t) ∧
      Tendsto v atTop (𝓝 (1 / s)) ∧ Tendsto m atTop (𝓝 φ) := by
  let w := s * v₀
  let r := fun t : ℝ ↦ Real.exp (-(2 * s * t))
  let p := fun t ↦ 1 + w + (w - 1) * r t ^ 2
  let q := fun t ↦ 1 + w - (w - 1) * r t ^ 2
  let c := (m₀ - φ) * (2 * w)
  have hw : 0 < w := mul_pos hs hv₀
  have hp₀ : p 0 = 2 * w := by simp only [p, r, mul_zero, neg_zero, Real.exp_zero]; ring
  have hq₀ : q 0 = 2 := by simp only [q, r, mul_zero, neg_zero, Real.exp_zero]; ring
  have hr : Tendsto r atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (show 0 < 2 * s by positivity))
  have hx : Tendsto (fun t ↦ (w - 1) * r t ^ 2) atTop (𝓝 0) := by
    simpa using (hr.pow 2).const_mul (w - 1)
  have hp : Tendsto p atTop (𝓝 (1 + w)) := by
    simpa only [add_zero] using! (tendsto_const_nhds (x := 1 + w)).add hx
  have hq : Tendsto q atTop (𝓝 (1 + w)) := by
    simpa only [sub_zero] using! (tendsto_const_nhds (x := 1 + w)).sub hx
  have ha : 1 + w ≠ 0 := by positivity
  refine ⟨fun t ↦ p t / q t / s, fun t ↦ φ + c * r t / p t, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hp₀, hq₀, w]
    field_simp
  · simp only [hp₀, show r 0 = 1 by simp [r], c, mul_one]
    field_simp
    ring
  · intro t ht
    have hrt : r t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hsq : 0 ≤ 1 - r t ^ 2 := sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le hrt)
    have hpt : 0 < p t := by
      rw [show p t = (1 - r t ^ 2) + w * (1 + r t ^ 2) by dsimp [p]; ring]
      positivity
    have hqt : 0 < q t := by
      rw [show q t = (1 + r t ^ 2) + w * (1 - r t ^ 2) by dsimp [q]; ring]
      positivity
    have dr : HasDerivAt r (-(2 * s) * r t) t := by
      apply ((hasDerivAt_id' t).const_mul (2 * s)).fun_neg.exp.congr_deriv
      dsimp [r]
      ring
    have dx := (dr.fun_pow 2).const_mul (w - 1)
    refine ⟨div_pos (div_pos hpt hqt) hs, shape_derivatives hs φ c hpt hqt ?_ ?_ dr⟩
    · apply (dx.const_add (1 + w)).congr_deriv
      dsimp [p, q]
      ring
    · apply (dx.const_sub (1 + w)).congr_deriv
      dsimp [p, q]
      ring
  · simpa only [div_self ha] using! (hp.div hq ha).div_const s
  · simpa only [mul_zero, zero_div, add_zero] using!
      (tendsto_const_nhds (x := φ)).add ((hr.const_mul c).div hp ha)

/- A lower derivative bound on a tail gives a linear lower bound there. -/
private lemma grows_of_derivative {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hd : ∀ t, HasDerivAt f (g t) t) (hg : ∀ᶠ t in atTop, c ≤ g t) :
    Tendsto f atTop atTop := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp hg
  have hf : Differentiable ℝ f := fun t ↦ (hd t).differentiableAt
  have hbound := (convex_Ici T).mul_sub_le_image_sub_of_le_deriv hf.continuous.continuousOn
    hf.differentiableOn (C := c) (fun x hx ↦ by
      rw [(hd x).deriv]
      exact hT x (interior_subset hx)) T le_rfl
  refine tendsto_atTop.2 fun B ↦ ?_
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (T + (B - f T) / c)] with t ht h
  have h' : (B - f T) / c ≤ t - T := by linarith
  linarith only [hbound t ht ht, (div_le_iff₀' hc).mp h']

/- Compare the numerator and the denominator times each candidate bound. The derivative
of their difference is an exponential times a function with strictly positive limit. -/
private lemma quotient_limit {a F G : ℝ → ℝ} {κ L : ℝ} (hκ : 0 < κ)
    (ha : Tendsto a atTop (𝓝 L)) (hF : Tendsto F atTop atTop)
    (dF : ∀ t, HasDerivAt F (F t * a t) t) (dG : ∀ t, HasDerivAt G (κ * F t) t)
    (hG : ∀ t ≥ 0, 0 < G t) : Tendsto (fun t ↦ F t / G t) atTop (𝓝 (L / κ)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hpos : 0 < L - b * κ := sub_pos.mpr ((lt_div_iff₀ hκ).mp hb)
    have h := (ha.sub (tendsto_const_nhds (x := b * κ))).pos_mul_atTop hpos hF
    have hd (t : ℝ) : HasDerivAt (fun x ↦ F x - b * G x) ((a t - b * κ) * F t) t := by
      apply ((dF t).fun_sub ((dG t).const_mul b)).congr_deriv
      ring
    have hlim := grows_of_derivative zero_lt_one hd (h.eventually_ge_atTop 1)
    filter_upwards [eventually_ge_atTop 0, hlim.eventually_gt_atTop 0] with t ht hlt
    exact (lt_div_iff₀ (hG t ht)).mpr (sub_pos.mp hlt)
  · intro b hb
    have hpos : 0 < b * κ - L := sub_pos.mpr ((div_lt_iff₀ hκ).mp hb)
    have h := ((tendsto_const_nhds (x := b * κ)).sub ha).pos_mul_atTop hpos hF
    have hd (t : ℝ) : HasDerivAt (fun x ↦ b * G x - F x) ((b * κ - a t) * F t) t := by
      apply (((dG t).const_mul b).fun_sub (dF t)).congr_deriv
      ring
    have hlim := grows_of_derivative zero_lt_one hd (h.eventually_ge_atTop 1)
    filter_upwards [eventually_ge_atTop 0, hlim.eventually_gt_atTop 0] with t ht hlt
    exact (div_lt_iff₀ (hG t ht)).mpr (sub_pos.mp hlt)

private lemma exists_mass {κ ρ₀ L : ℝ} (hκ : 0 < κ) (hρ₀ : 0 < ρ₀) {a : ℝ → ℝ}
    (ha : Continuous a) (haL : Tendsto a atTop (𝓝 L)) :
    ∃ ρ : ℝ → ℝ, ρ 0 = ρ₀ ∧ (∀ t ≥ 0, 0 < ρ t ∧
      HasDerivAt ρ ((a t - κ * ρ t) * ρ t) t) ∧ (0 < L → Tendsto ρ atTop (𝓝 (L / κ))) := by
  let A := fun t ↦ ∫ x in (0 : ℝ)..t, a x
  let F := fun t ↦ Real.exp (A t)
  let G := fun t ↦ ρ₀⁻¹ + κ * ∫ x in (0 : ℝ)..t, F x
  have dA (t : ℝ) : HasDerivAt A (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  have dF (t : ℝ) : HasDerivAt F (F t * a t) t := (dA t).exp
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (dF t).continuousAt
  have dG (t : ℝ) : HasDerivAt G (κ * F t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
    exact (h.const_mul κ).const_add _
  have hG (t : ℝ) (ht : 0 ≤ t) : 0 < G t := by
    have hI : 0 ≤ ∫ x in (0 : ℝ)..t, F x :=
      intervalIntegral.integral_nonneg ht fun x _ ↦ (Real.exp_pos _).le
    exact add_pos_of_pos_of_nonneg (inv_pos.mpr hρ₀) (mul_nonneg hκ.le hI)
  refine ⟨fun t ↦ F t / G t, ?_, ?_, ?_⟩
  · simp [F, G, A]
  · intro t ht
    have hGt := hG t ht
    refine ⟨div_pos (Real.exp_pos _) hGt, ?_⟩
    apply ((dF t).fun_div (dG t) hGt.ne').congr_deriv
    field_simp
  · intro hL
    have hA := grows_of_derivative (half_pos hL) dA
      ((haL.eventually_const_lt (half_lt_self hL)).mono fun _ h ↦ h.le)
    exact quotient_limit hκ haL (Real.tendsto_exp_atTop.comp hA) dF dG hG

/- In precision coordinates the exponent is polynomial. This also avoids differentiating
through the nonnegative-real coercion in the variance parameter. -/
private noncomputable def profile (v m ρ y : ℝ) : ℝ :=
  ρ * Real.sqrt v / Real.sqrt (2 * Real.pi) * Real.exp (-(y - m) ^ 2 * v / 2)

private lemma profile_eq {v : ℝ} (hv : 0 < v) (m ρ y : ℝ) :
    profile v m ρ y = ρ * gaussianPDFReal m (Real.toNNReal (1 / v)) y := by
  have he : -(y - m) ^ 2 / (2 * (1 / v)) = -(y - m) ^ 2 * v / 2 := by
    field_simp
  rw [profile, gaussianPDFReal, Real.coe_toNNReal _ (by positivity), he, mul_one_div,
    Real.sqrt_div (by positivity), inv_div]
  ring

private lemma profile_slice {v : ℝ} (hv : 0 < v) (m ρ : ℝ) :
    Integrable (profile v m ρ) ∧ ContDiff ℝ 2 (profile v m ρ) ∧
      ρ = ∫ y, profile v m ρ y := by
  have he : profile v m ρ = fun y ↦ ρ * gaussianPDFReal m (Real.toNNReal (1 / v)) y :=
    funext (profile_eq hv m ρ)
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact (integrable_gaussianPDFReal _ _).const_mul _
  · unfold profile
    fun_prop
  · have hvar : Real.toNNReal (1 / v) ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
    rw [he, integral_const_mul, integral_gaussianPDFReal_eq_one _ hvar, mul_one]

private lemma profile_second (v m ρ y : ℝ) :
    iteratedDeriv 2 (profile v m ρ) y = ((y - m) ^ 2 * v ^ 2 - v) * profile v m ρ y := by
  have h (x : ℝ) : HasDerivAt (profile v m ρ) (-(x - m) * v * profile v m ρ x) x := by
    have hd := ((((hasDerivAt_id' x).sub_const m).fun_pow 2).fun_neg.mul_const v).div_const 2
    apply (hd.exp.const_mul (ρ * Real.sqrt v / Real.sqrt (2 * Real.pi))).congr_deriv
    unfold profile
    ring
  have h' : deriv (profile v m ρ) = fun x ↦ -(x - m) * v * profile v m ρ x :=
    funext fun x ↦ (h x).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h']
  have hd := (((hasDerivAt_id' y).sub_const m).fun_neg.mul_const v).fun_mul (h y)
  rw [hd.deriv]
  ring

/- Combining the normalising factor with the mass cancels the inverse precision term. -/
private lemma amplitude_derivative {D γ κ φ t : ℝ} {v m ρ : ℝ → ℝ} (hv : 0 < v t)
    (dv : HasDerivAt v (2 * (1 - D * (v t) ^ 2)) t)
    (dρ : HasDerivAt ρ ((γ - 1 / v t - (m t - φ) ^ 2 - κ * ρ t) * ρ t) t) :
    HasDerivAt (fun x ↦ ρ x * Real.sqrt (v x))
      ((γ - (m t - φ) ^ 2 - κ * ρ t - D * v t) * (ρ t * Real.sqrt (v t))) t := by
  have hs : 0 < Real.sqrt (v t) := Real.sqrt_pos.mpr hv
  have he : 2 * (1 - D * v t ^ 2) / (2 * Real.sqrt (v t)) =
      (1 / v t - D * v t) * Real.sqrt (v t) := by
    field_simp
    rw [Real.sq_sqrt hv.le]
    ring
  apply (dρ.fun_mul ((dv.sqrt hv.ne').congr_deriv he)).congr_deriv
  ring

private lemma profile_equation {D γ κ φ t : ℝ} {v m ρ : ℝ → ℝ} (hv : 0 < v t)
    (dv : HasDerivAt v (2 * (1 - D * (v t) ^ 2)) t)
    (dm : HasDerivAt m (2 / v t * (φ - m t)) t)
    (dρ : HasDerivAt ρ ((γ - 1 / v t - (m t - φ) ^ 2 - κ * ρ t) * ρ t) t) (y : ℝ) :
    HasDerivAt (fun x ↦ profile (v x) (m x) (ρ x) y)
      (D * iteratedDeriv 2 (profile (v t) (m t) (ρ t)) y +
        profile (v t) (m t) (ρ t) y * (γ - (y - φ) ^ 2 - κ * ρ t)) t := by
  have de : HasDerivAt (fun x ↦ -(y - m x) ^ 2 * v x / 2)
      (2 * (y - m t) * (φ - m t) - (y - m t) ^ 2 * (1 - D * (v t) ^ 2)) t := by
    apply ((((dm.const_sub y).fun_pow 2).fun_neg.fun_mul dv).div_const 2).congr_deriv
    norm_num
    field_simp
    ring
  have da := (amplitude_derivative hv dv dρ).div_const (Real.sqrt (2 * Real.pi))
  rw [profile_second]
  apply (da.fun_mul de.exp).congr_deriv
  unfold profile
  ring

/- Extend the coefficient continuously to the negative half-line for the two primitives.
Only its values on the nonnegative half-line enter the equations and limit. -/
private lemma mass_for_shape {s γ κ φ ρ₀ : ℝ} {v m : ℝ → ℝ} (hs : 0 < s) (hκ : 0 < κ)
    (hρ₀ : 0 < ρ₀) (hv : ∀ t ≥ 0, 0 < v t) (cv : ContinuousOn v (Ici 0))
    (cm : ContinuousOn m (Ici 0)) (lv : Tendsto v atTop (𝓝 (1 / s)))
    (lm : Tendsto m atTop (𝓝 φ)) :
    ∃ ρ : ℝ → ℝ, ρ 0 = ρ₀ ∧ (∀ t ≥ 0, 0 < ρ t ∧
      HasDerivAt ρ ((γ - 1 / v t - (m t - φ) ^ 2 - κ * ρ t) * ρ t) t) ∧
      (s < γ → Tendsto ρ atTop (𝓝 ((γ - s) / κ))) := by
  let a := fun t ↦ γ - 1 / v t - (m t - φ) ^ 2
  have ca : ContinuousOn a (Ici 0) :=
    (continuousOn_const.sub (continuousOn_const.div cv fun t ht ↦ (hv t ht).ne')).sub
      ((cm.sub continuousOn_const).pow 2)
  have la : Tendsto a atTop (𝓝 (γ - s)) := by
    have hi := (tendsto_const_nhds (x := (1 : ℝ))).div lv (by positivity)
    simpa only [one_div_one_div, sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero] using!
      ((tendsto_const_nhds (x := γ)).sub hi).sub ((lm.sub_const φ).pow 2)
  have hmax : Tendsto (fun t : ℝ ↦ max t 0) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ le_max_left t 0) tendsto_id
  have hc := ca.comp_continuous (continuous_id.max (continuous_const (y := (0 : ℝ))))
    (fun t ↦ le_max_right t 0)
  obtain ⟨ρ, hzero, hρ, hlim⟩ := exists_mass hκ hρ₀ hc (la.comp hmax)
  refine ⟨ρ, hzero, ?_, fun h ↦ hlim (sub_pos.mpr h)⟩
  intro t ht
  simpa only [Function.comp_apply, id_eq, max_eq_left ht, a] using hρ t ht

public section

/-- Let $D, \gamma, \kappa, \rho_0, \sigma_0 > 0$ and $\varphi, m_0 \in \mathbb R$. On
$t \ge 0$, $y \in \mathbb R$, the phenotype equation

$$
\partial_t n = D\,\partial_y^2 n + n\bigl(\gamma-(y-\varphi)^2-\kappa\rho(t)\bigr),
\qquad \rho(t)=\int_{\mathbb R} n(t,y)\,dy,
$$

has a nonnegative solution with integrable, twice continuously differentiable trait slices and
initial density $n(0,y)=\rho_0\,g_{m_0,\sigma_0^2}(y)$, where $g_{m,s}$ is the normal density
with mean $m$ and variance $s$. At all $t \ge 0$ this solution has
$n(t,y)=\rho(t)\,g_{m(t),1/v(t)}(y)$ and $v(t)>0$. The inverse variance $v$, mean $m$, and mass
$\rho$ have initial values $1/\sigma_0^2$, $m_0$, and $\rho_0$, and obey

$$
v'=2(1-Dv^2),\qquad m'=\frac{2}{v}(\varphi-m),\qquad
\rho'=\bigl(\gamma-1/v-(m-\varphi)^2-\kappa\rho\bigr)\rho.
$$

Time derivatives at zero are right derivatives. As $t\to\infty$, $v\to 1/\sqrt{D}$ and
$m\to\varphi$; if $\gamma>\sqrt{D}$, then $\rho\to(\gamma-\sqrt{D})/\kappa$. The finite-time
equations do not require the sign assumption on $\gamma$, and the mass limit has its own stronger
hypothesis, so positivity of $\gamma$ is retained only to match the stated model.

Source: A. Ardaševa et al., *Evolutionary dynamics of competing phenotype-structured populations
in periodically fluctuating environments*, J. Math. Biol. 80 (2020), 775–807,
<https://doi.org/10.1007/s00285-019-01441-5>, Proposition 1 (Gaussian reduction for competing
populations), as reported for the single-population model by T. Lorenzi, K. J. Painter and C. Villa,
*Phenotype structuring in collective cell migration: a tutorial of mathematical models and methods*,
J. Math. Biol. 90 (2025), article 61, <https://doi.org/10.1007/s00285-025-02223-y>, Eqs. (10)–(12)
and §4.2.2, Eqs. (31)–(33).
The source does not prove the three fixed-$D$ time limits as stated here. -/
theorem exists_gaussian_solution (D γ κ φ ρ₀ σ₀ m₀ : ℝ)
    (hD : 0 < D) (_hγ : 0 < γ) (hκ : 0 < κ) (hρ₀ : 0 < ρ₀) (hσ₀ : 0 < σ₀) :
    ∃ (n : ℝ → ℝ → ℝ) (v m ρ : ℝ → ℝ),
      (∀ y, n 0 y = ρ₀ * gaussianPDFReal m₀ (Real.toNNReal (σ₀ ^ 2)) y) ∧
      v 0 = 1 / σ₀ ^ 2 ∧ m 0 = m₀ ∧ ρ 0 = ρ₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        0 < v t ∧ Integrable (n t) ∧ ContDiff ℝ 2 (n t) ∧ ρ t = ∫ y, n t y) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ y : ℝ,
        0 ≤ n t y ∧ n t y = ρ t * gaussianPDFReal (m t) (Real.toNNReal (1 / v t)) y ∧
        HasDerivWithinAt (fun s ↦ n s y)
          (D * iteratedDeriv 2 (n t) y + n t y * (γ - (y - φ) ^ 2 - κ * ρ t)) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt v (2 * (1 - D * (v t) ^ 2)) (Ici 0) t ∧
        HasDerivWithinAt m (2 / v t * (φ - m t)) (Ici 0) t ∧
        HasDerivWithinAt ρ ((γ - 1 / v t - (m t - φ) ^ 2 - κ * ρ t) * ρ t) (Ici 0) t) ∧
      Tendsto v atTop (𝓝 (1 / Real.sqrt D)) ∧ Tendsto m atTop (𝓝 φ) ∧
      (Real.sqrt D < γ → Tendsto ρ atTop (𝓝 ((γ - Real.sqrt D) / κ))) := by
  have hs := Real.sqrt_pos.mpr hD
  have hshape := exists_shape hs (show 0 < 1 / σ₀ ^ 2 by positivity) φ m₀
  rw [Real.sq_sqrt hD.le] at hshape
  obtain ⟨v, m, hv₀, hm₀, hd, lv, lm⟩ := hshape
  have cv : ContinuousOn v (Ici 0) := fun t ht ↦
    (hd t ht).2.1.continuousAt.continuousWithinAt
  have cm : ContinuousOn m (Ici 0) := fun t ht ↦
    (hd t ht).2.2.continuousAt.continuousWithinAt
  obtain ⟨ρ, hzero, hρ, lρ⟩ := mass_for_shape (γ := γ) hs hκ hρ₀
    (fun t ht ↦ (hd t ht).1) cv cm lv lm
  refine ⟨fun t ↦ profile (v t) (m t) (ρ t), v, m, ρ, ?_, hv₀, hm₀, hzero,
    ?_, ?_, ?_, lv, lm, lρ⟩
  · intro y
    exact (profile_eq (hd 0 le_rfl).1 (m 0) (ρ 0) y).trans (by
      rw [hv₀, hm₀, hzero, one_div_one_div])
  · intro t ht
    exact ⟨(hd t ht).1, profile_slice (hd t ht).1 _ _⟩
  · intro t ht y
    obtain ⟨hv, dv, dm⟩ := hd t ht
    obtain ⟨hpos, dρ⟩ := hρ t ht
    refine ⟨?_, profile_eq hv _ _ _, (profile_equation hv dv dm dρ y).hasDerivWithinAt⟩
    simp only [profile_eq hv]
    exact mul_nonneg hpos.le (gaussianPDFReal_nonneg _ _ _)
  · intro t ht
    exact ⟨(hd t ht).2.1.hasDerivWithinAt, (hd t ht).2.2.hasDerivWithinAt,
      (hρ t ht).2.hasDerivWithinAt⟩

end

end WantedExt.Biology.GaussianPhenotypeLogisticWanted
