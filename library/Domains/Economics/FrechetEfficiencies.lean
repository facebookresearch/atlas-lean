/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Fréchet distribution of efficiencies

Let `0 < α < 1` and `m, ζ > 0`. The measure `upstreamIntensity m ζ`, written `ν`, lives on
`(0, ∞)` and has density `m ζ z^(-ζ-1)` with respect to Lebesgue measure, so that
`ν((z, ∞)) = m z^(-ζ)` for `z > 0`. A function `F : ℝ → ℝ` solves the fixed-point equation of
the efficiencies, `SolvesFixedPoint α m ζ F`, when
`F q = exp (-∫_{(0,∞)} (1 - F ((q / z)^(1 / α))) dν(z))` for every `q > 0`. The Fréchet
distribution function `frechetCDF θ ζ` is `q ↦ exp (-θ q^(-ζ))` on `(0, ∞)` and `0` elsewhere.
For `θ > 0`, it solves the equation if and only if `θ = (m Γ(1 - α))^(1 / (1 - α))`.

## Main definitions

* `upstreamIntensity m ζ`: the measure `ν`.
* `frechetCDF θ ζ`: the Fréchet distribution function.
* `SolvesFixedPoint α m ζ F`: `F` satisfies the fixed-point equation at every `q > 0`.

## Main statements

* `frechetEfficiencies_fixedPoint_iff`: for `θ > 0`, `frechetCDF θ ζ` solves the fixed-point
  equation if and only if `θ = (m Γ(1 - α))^(1 / (1 - α))`.

## Implementation notes

The declarations keep the full names under which `WantedExt` stated them.
For `q, z > 0`, `1 - frechetCDF θ ζ ((q / z)^(1 / α)) = 1 - exp (-c z^p)` with
`c = θ q^(-ζ/α)` and `p = ζ / α > ζ`. An integration by parts on `(0, ∞)` against
`z^(-ζ-1) = (-z^(-ζ) / ζ)'` turns `∫_{(0,∞)} (1 - exp (-c z^p)) z^(-ζ-1) dz` into a Gamma
integral, equal to `c^α Γ(1 - α) / ζ`. The integral in the equation is therefore
`m Γ(1 - α) θ^α q^(-ζ)`, and the equation at `q` reads `θ q^(-ζ) = m Γ(1 - α) θ^α q^(-ζ)`. The
source evaluates the same integral after the change of variables `x = (q / z)^(1 / α)`.

## References

* [E. Oberfield, *A theory of input–output architecture* (§3, equation (12), p. 573; §4,
  Assumption 2 and equation (13), p. 575)][oberfield2018architecture]
-/

@[expose] public section

namespace WantedExt.Economics.FrechetEfficienciesWanted

noncomputable def upstreamIntensity (m ζ : ℝ) : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Ioi 0)).withDensity fun z =>
    ENNReal.ofReal (m * ζ * z ^ (-ζ - 1))

noncomputable def frechetCDF (θ ζ : ℝ) : ℝ → ℝ :=
  fun q => if 0 < q then Real.exp (-θ * q ^ (-ζ)) else 0

noncomputable def SolvesFixedPoint (α m ζ : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ q > 0, F q = Real.exp (-∫ z in Set.Ioi 0, (1 - F ((q / z) ^ (1 / α)))
    ∂(upstreamIntensity m ζ))

open MeasureTheory Set Filter Topology Real

/-- For `c, z > 0`, `1 - exp (-c z^p)` lies in `[0, 1]` and is at most `c z^p`. -/
private lemma one_sub_exp_bounds {c p z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    0 ≤ 1 - exp (-c * z ^ p) ∧ 1 - exp (-c * z ^ p) ≤ c * z ^ p ∧
      1 - exp (-c * z ^ p) ≤ 1 := by
  have hzp : 0 < z ^ p := rpow_pos_of_pos hz p
  refine ⟨?_, ?_, ?_⟩
  · have : exp (-c * z ^ p) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    linarith
  · linarith [add_one_le_exp (-c * z ^ p)]
  · linarith [exp_pos (-c * z ^ p)]

/-- For `0 < ζ < p` and `c > 0`, `(1 - exp (-c z^p)) z^(-ζ-1)` is integrable on `(0, ∞)`: it is
at most `c z^(p-ζ-1)` on `(0, 1]` and at most `z^(-ζ-1)` on `(1, ∞)`. -/
private lemma integrableOn_one_sub_exp_mul_rpow {ζ p c : ℝ} (hζ : 0 < ζ) (hζp : ζ < p)
    (hc : 0 < c) :
    IntegrableOn (fun z : ℝ => (1 - exp (-c * z ^ p)) * z ^ (-ζ - 1)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun z : ℝ => (1 - exp (-c * z ^ p)) * z ^ (-ζ - 1)) :=
    ((measurable_const.sub (measurable_exp.comp (measurable_const.mul
      (measurable_id.pow_const p)))).mul (measurable_id.pow_const _)).aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hg : IntegrableOn (fun z : ℝ => c * z ^ (p - ζ - 1)) (Ioc 0 1) :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul c).1
    refine hg.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz => ?_)
    obtain ⟨h1, h2, -⟩ := one_sub_exp_bounds (p := p) hc hz.1
    have h3 : 0 < z ^ (-ζ - 1) := rpow_pos_of_pos hz.1 _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h3.le),
      show p - ζ - 1 = p + (-ζ - 1) by ring, rpow_add hz.1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 h3.le
  · have hg : IntegrableOn (fun z : ℝ => z ^ (-ζ - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hg.mono' hmeas.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz => ?_)
    have hz0 : (0 : ℝ) < z := zero_lt_one.trans hz
    obtain ⟨h1, -, h2⟩ := one_sub_exp_bounds (p := p) hc hz0
    have h3 : 0 < z ^ (-ζ - 1) := rpow_pos_of_pos hz0 _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h3.le)]
    exact mul_le_of_le_one_left h3.le h2

/-- For `0 < ζ < p` and `c > 0`, the boundary term `(1 - exp (-c z^p)) (-z^(-ζ) / ζ)` tends to
`0` as `z → 0⁺`, being at most `(c / ζ) z^(p-ζ)` in absolute value. -/
private lemma tendsto_boundary_nhdsGT_zero {ζ p c : ℝ} (hζ : 0 < ζ) (hζp : ζ < p)
    (hc : 0 < c) :
    Tendsto (fun z : ℝ => (1 - exp (-c * z ^ p)) * -(z ^ (-ζ) / ζ)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => z ^ (p - ζ)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (p - ζ))) :=
    ((continuousAt_rpow_const 0 (p - ζ) (Or.inr (by linarith))).tendsto).mono_left
      nhdsWithin_le_nhds
  rw [zero_rpow (by linarith)] at h
  have hlim : Tendsto (fun z : ℝ => c / ζ * z ^ (p - ζ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h.const_mul (c / ζ)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  obtain ⟨h1, h2, -⟩ := one_sub_exp_bounds (p := p) hc hz
  have h3 : 0 ≤ z ^ (-ζ) / ζ := div_nonneg (rpow_pos_of_pos hz _).le hζ.le
  rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1,
    abs_of_nonneg h3, show p - ζ = p + -ζ by ring, rpow_add hz]
  calc (1 - exp (-c * z ^ p)) * (z ^ (-ζ) / ζ) ≤ c * z ^ p * (z ^ (-ζ) / ζ) :=
        mul_le_mul_of_nonneg_right h2 h3
    _ = c / ζ * (z ^ p * z ^ (-ζ)) := by ring

/-- For `ζ, c > 0`, the boundary term `(1 - exp (-c z^p)) (-z^(-ζ) / ζ)` tends to `0` as
`z → ∞`, being at most `z^(-ζ) / ζ` in absolute value. -/
private lemma tendsto_boundary_atTop {ζ p c : ℝ} (hζ : 0 < ζ) (hc : 0 < c) :
    Tendsto (fun z : ℝ => (1 - exp (-c * z ^ p)) * -(z ^ (-ζ) / ζ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun z : ℝ => z ^ (-ζ) / ζ) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hζ).div_const ζ
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with z hz
  obtain ⟨h1, -, h2⟩ := one_sub_exp_bounds (p := p) hc hz
  have h3 : 0 ≤ z ^ (-ζ) / ζ := div_nonneg (rpow_pos_of_pos hz _).le hζ.le
  rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1,
    abs_of_nonneg h3]
  exact mul_le_of_le_one_left h3 h2

/-- For `0 < ζ < p` and `c > 0`,
`∫_{(0,∞)} (1 - exp (-c z^p)) z^(-ζ-1) dz = c^(ζ/p) Γ(1 - ζ/p) / ζ`.
Integrating by parts against `z^(-ζ-1) = (-z^(-ζ) / ζ)'` turns the left side into
`(c p / ζ) ∫_{(0,∞)} z^(p-ζ-1) exp (-c z^p) dz`, a Gamma integral. -/
private lemma integral_one_sub_exp_mul_rpow {ζ p c : ℝ} (hζ : 0 < ζ) (hζp : ζ < p)
    (hc : 0 < c) :
    ∫ z in Ioi (0 : ℝ), (1 - exp (-c * z ^ p)) * z ^ (-ζ - 1) =
      c ^ (ζ / p) * Gamma (1 - ζ / p) / ζ := by
  have hp : 0 < p := hζ.trans hζp
  have hu : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt (fun z : ℝ => 1 - exp (-c * z ^ p))
      (exp (-c * z ^ p) * (c * (p * z ^ (p - 1)))) z := by
    intro z hz
    convert (((hasDerivAt_rpow_const (p := p) (Or.inl (ne_of_gt hz))).const_mul
      (-c)).exp).const_sub 1 using 1
    ring
  have hv : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt (fun z : ℝ => -(z ^ (-ζ) / ζ)) (z ^ (-ζ - 1)) z := by
    intro z hz
    convert ((hasDerivAt_rpow_const (p := -ζ) (Or.inl (ne_of_gt hz))).div_const ζ).neg using 1
    field_simp
  have hu'v : EqOn (fun z : ℝ => -(c * p / ζ) * (z ^ (p - ζ - 1) * exp (-c * z ^ p)))
      (fun z => exp (-c * z ^ p) * (c * (p * z ^ (p - 1))) * -(z ^ (-ζ) / ζ)) (Ioi 0) := by
    intro z (hz : 0 < z)
    dsimp only
    rw [show p - ζ - 1 = (p - 1) + -ζ by ring, rpow_add hz]
    field_simp
  have hgamma : IntegrableOn
      (fun z : ℝ => -(c * p / ζ) * (z ^ (p - ζ - 1) * exp (-c * z ^ p))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) hp hc).const_mul _
  have hIBP := integral_Ioi_mul_deriv_eq_deriv_mul hu hv
    (integrableOn_one_sub_exp_mul_rpow hζ hζp hc) (hgamma.congr_fun hu'v measurableSet_Ioi)
    (tendsto_boundary_nhdsGT_zero hζ hζp hc) (tendsto_boundary_atTop hζ hc)
  rw [hIBP, ← setIntegral_congr_fun measurableSet_Ioi hu'v, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow hp (by linarith) hc,
    show p - ζ - 1 + 1 = p - ζ by ring, show -(p - ζ) / p = ζ / p - 1 by field_simp; ring,
    show (p - ζ) / p = 1 - ζ / p by field_simp, rpow_sub_one hc.ne']
  field_simp
  ring

/-- For `q > 0`, the integral in the fixed-point equation at the Fréchet distribution function
`F_θ = frechetCDF θ ζ` is `m Γ(1 - α) θ^α q^(-ζ)`. Here `1 - F_θ((q / z)^(1 / α))` is
`1 - exp (-c z^(ζ/α))` with `c = θ / q^(ζ/α)`. -/
private lemma integral_one_sub_frechetCDF {α m ζ θ q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hζ : 0 < ζ) (hθ : 0 < θ) (hq : 0 < q) :
    ∫ z in Ioi 0, (1 - frechetCDF θ ζ ((q / z) ^ (1 / α))) ∂(upstreamIntensity m ζ) =
      m * Gamma (1 - α) * θ ^ α * q ^ (-ζ) := by
  have hc : 0 < θ / q ^ (ζ / α) := div_pos hθ (rpow_pos_of_pos hq _)
  have hζp : ζ < ζ / α := by
    rw [lt_div_iff₀ hα0]
    exact mul_lt_of_lt_one_right hζ hα1
  have hmeas : Measurable fun z : ℝ => ENNReal.ofReal (m * ζ * z ^ (-ζ - 1)) :=
    (measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal
  rw [upstreamIntensity, setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_self]
  calc ∫ z in Ioi 0, (ENNReal.ofReal (m * ζ * z ^ (-ζ - 1))).toReal •
        (1 - frechetCDF θ ζ ((q / z) ^ (1 / α)))
      = ∫ z in Ioi 0, m * ζ * ((1 - exp (-(θ / q ^ (ζ / α)) * z ^ (ζ / α))) *
          z ^ (-ζ - 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun z hz => ?_)
        have hz0 : (0 : ℝ) < z := hz
        have hqz : 0 < q / z := div_pos hq hz0
        have hpos : 0 < (q / z) ^ (1 / α) := rpow_pos_of_pos hqz _
        simp only [frechetCDF, ite_eq_left hpos, smul_eq_mul]
        rw [ENNReal.toReal_ofReal (by positivity), ← rpow_mul hqz.le,
          show 1 / α * -ζ = -(ζ / α) by ring, rpow_neg hqz.le, div_rpow hq.le hz0.le, inv_div,
          show -θ * (z ^ (ζ / α) / q ^ (ζ / α)) = -(θ / q ^ (ζ / α)) * z ^ (ζ / α) by ring]
        ring
    _ = m * ζ * ((θ / q ^ (ζ / α)) ^ α * Gamma (1 - α) / ζ) := by
        rw [integral_const_mul, integral_one_sub_exp_mul_rpow hζ hζp hc,
          show ζ / (ζ / α) = α by field_simp]
    _ = m * Gamma (1 - α) * θ ^ α * q ^ (-ζ) := by
        rw [div_rpow hθ.le (rpow_nonneg hq.le _), ← rpow_mul hq.le,
          show ζ / α * α = ζ by field_simp, rpow_neg hq.le]
        field_simp

/-- **Which Fréchet distributions solve the efficiencies fixed-point equation.**
Let $0<\alpha<1$ and $m,\zeta,\theta>0$. On $(0,\infty)$ let $\nu$ have density
$m\zeta z^{-\zeta-1}$ with respect to Lebesgue measure. Let $F(q)=\exp(-\theta q^{-\zeta})$ for
$q>0$ and $F(q)=0$ otherwise. Then $F(q)=\exp(-\int_{(0,\infty)}[1-F((q/z)^{1/\alpha})]\,\nu(dz))$
for every $q>0$ if and only if $\theta=(m\Gamma(1-\alpha))^{1/(1-\alpha)}$.

Source: E. Oberfield, "A theory of input–output architecture", Econometrica
86(2):559–589, 2018, https://doi.org/10.3982/ECTA10731: Section 4, Assumption 2 and
the Fréchet solution of equation (12) of Section 3 (pp. 575–576). -/
theorem frechetEfficiencies_fixedPoint_iff
    (α m ζ θ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hζ : 0 < ζ) (hθ : 0 < θ) :
    SolvesFixedPoint α m ζ (frechetCDF θ ζ)
      ↔ θ = (m * Real.Gamma (1 - α)) ^ ((1 - α)⁻¹) := by
  have hG : 0 < m * Gamma (1 - α) := mul_pos hm (Gamma_pos_of_pos (by linarith))
  have h1α : 1 - α ≠ 0 := by linarith
  have hF : ∀ q > 0, frechetCDF θ ζ q = exp (-θ * q ^ (-ζ)) := fun q hq => ite_eq_left hq
  have hiff : SolvesFixedPoint α m ζ (frechetCDF θ ζ) ↔ θ = m * Gamma (1 - α) * θ ^ α := by
    constructor
    · intro h
      have h1 := h 1 one_pos
      rw [hF 1 one_pos, integral_one_sub_frechetCDF hα0 hα1 hm hζ hθ one_pos] at h1
      simp only [one_rpow, mul_one] at h1
      linarith [exp_injective h1]
    · intro h q hq
      rw [hF q hq, integral_one_sub_frechetCDF hα0 hα1 hm hζ hθ hq, ← h, neg_mul]
  rw [hiff]
  constructor
  · intro h
    have h3 : θ ^ (1 - α) = m * Gamma (1 - α) := by
      rw [rpow_sub hθ, rpow_one, div_eq_iff (rpow_pos_of_pos hθ α).ne']
      exact h
    rw [← h3, ← rpow_mul hθ.le, mul_inv_cancel₀ h1α, rpow_one]
  · intro h
    have h3 : θ ^ (1 - α) = m * Gamma (1 - α) := by
      rw [h, ← rpow_mul hG.le, inv_mul_cancel₀ h1α, rpow_one]
    calc θ = θ ^ (1 - α) * θ ^ α := by rw [← rpow_add hθ, sub_add_cancel, rpow_one]
      _ = m * Gamma (1 - α) * θ ^ α := by rw [h3]

end WantedExt.Economics.FrechetEfficienciesWanted
