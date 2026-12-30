/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Economics.Inequality.LogWealth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Stationary wealth is double Pareto

In the economy of Kasa and Lei (`Domains.Economics.Inequality.LogWealth`), log wealth has the
stationary density $\bar c\, e^{\varphi_1 (x - x_0)}$ left of $x_0$ and
$\bar c\, e^{\varphi_2 (x - x_0)}$ right of it, where $\varphi_1 > 0 > \varphi_2$ are the roots of
$\Gamma$ and $\bar c = \varphi_1 \varphi_2 / (\varphi_2 - \varphi_1)$. This file shows that wealth
$w = e^x$ then has the double Pareto density $c_1 w^{\varphi_1 - 1}$ on $(0, w_0]$ and
$c_2 w^{\varphi_2 - 1}$ above $w_0 = e^{x_0}$, with $c_i = \bar c\, w_0^{-\varphi_i}$, and that
mean wealth is finite exactly when $\varphi_2 < -1$.

## Main results

* `wealth_law_and_mean_lt_top_iff`: the law of wealth has the double Pareto density, and mean
  wealth is finite if and only if $\varphi_2 < -1$.

## References

* [K. Kasa and X. Lei, *Risk, uncertainty, and the dynamics of inequality*][kasa2018risk]
  (Section 4.1, Corollary 4.3 with (4.19), and the discussion after it of the restriction
  $|\varphi_2| > 1$ for finite mean wealth) (not read; unverified)
-/

public section

namespace Domains.Economics.LogWealth

open Real Set MeasureTheory
open WantedExt.Economics.LogWealthWanted
open scoped ENNReal

-- Change of variables `w = e^x`: if `G` vanishes on `(-∞, 0]` and `e^x G(e^x) = F(x)` for every
-- `x`, the image under `exp` of the measure with density `F` has density `G`.
private theorem map_exp_withDensity {F G : ℝ → ℝ≥0∞} (hG0 : ∀ w ≤ 0, G w = 0)
    (hFG : ∀ x, ENNReal.ofReal (exp x) * G (exp x) = F x) :
    (volume.withDensity F).map exp = volume.withDensity G := by
  ext A hA
  have hA' : MeasurableSet (exp ⁻¹' A) := measurable_exp hA
  rw [Measure.map_apply measurable_exp hA, withDensity_apply _ hA', withDensity_apply _ hA]
  have himage : exp '' (exp ⁻¹' A) = Ioi 0 ∩ A := by
    rw [image_preimage_eq_inter_range, range_exp, inter_comm]
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul hA'
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn G
  rw [himage, ← Measure.restrict_restrict measurableSet_Ioi] at hcov
  rw [← lintegral_add_compl G (μ := volume.restrict A) (measurableSet_Ioi (a := 0)), hcov,
    setLIntegral_eq_zero measurableSet_Ioi.compl fun w hw => hG0 w (not_lt.1 hw), add_zero]
  refine setLIntegral_congr_fun hA' fun x _ => ?_
  rw [abs_of_pos (exp_pos x), hFG]

/-- **Stationary wealth is double Pareto.** Let $\delta, a_0, b_0, x_0 \in \mathbb R$ with
$\delta > 0$ and $b_0 > 0$, let $\varphi_1 > 0 > \varphi_2$ be roots of
$\Gamma(s) = \tfrac12 b_0^2 s^2 - a_0 s - \delta$, and let $f$ be a stationary density of log
wealth, which is double exponential with exponents $\varphi_1$ and $\varphi_2$ and peak
$\bar c = \varphi_1 \varphi_2 / (\varphi_2 - \varphi_1)$ at $x_0$. Then wealth $w = e^x$, whose
law is the image under $\exp$ of the law with density $f$, has the density

$$g(w) = \begin{cases} c_1\, w^{\varphi_1 - 1}, & 0 < w \le w_0, \\
c_2\, w^{\varphi_2 - 1}, & w > w_0, \end{cases} \qquad w_0 = e^{x_0},\quad
c_1 = \bar c\, w_0^{-\varphi_1},\quad c_2 = \bar c\, w_0^{-\varphi_2},$$

with $g(w) = 0$ for $w \le 0$: a double Pareto density with upper tail exponent $-\varphi_2$.
Mean wealth $\int w\, g(w)\, dw$ is finite if and only if $\varphi_2 < -1$.

The Lean form is introduced here.

Source: as stated on the repository page *Stationary wealth is double Pareto*
(`double-pareto-wealth-with-random-lifetimes/stationary-wealth-is-double-pareto.md` under
`graph/roadmap/Economics/labor-and-distribution/wealth-and-income-distribution`), which credits
[K. Kasa and X. Lei, *Risk, uncertainty, and the dynamics of inequality*][kasa2018risk]
(Section 4.1, Corollary 4.3 with (4.19), and the discussion after it of the restriction
$|\varphi_2| > 1$ for finite mean wealth) (not read; unverified). -/
theorem wealth_law_and_mean_lt_top_iff (δ a₀ b₀ x₀ : ℝ) (hδ : 0 < δ) (hb₀ : 0 < b₀)
    {φ₁ φ₂ : ℝ} (hφ₁ : 0 < φ₁) (hφ₂ : φ₂ < 0) (h₁ : gamma δ a₀ b₀ φ₁ = 0)
    (h₂ : gamma δ a₀ b₀ φ₂ = 0) {f : ℝ → ℝ} (hf : (stationary_density δ a₀ b₀ x₀ hδ hb₀).1 f) :
    let c := φ₁ * φ₂ / (φ₂ - φ₁)
    let w₀ := exp x₀
    let g : ℝ → ℝ := fun w =>
      if w ≤ 0 then 0
      else if w ≤ w₀ then c * w₀ ^ (-φ₁) * w ^ (φ₁ - 1)
      else c * w₀ ^ (-φ₂) * w ^ (φ₂ - 1)
    (volume.withDensity fun x => ENNReal.ofReal (f x)).map exp =
        volume.withDensity (fun w => ENNReal.ofReal (g w)) ∧
      ((∫⁻ w, ENNReal.ofReal w ∂(volume.withDensity fun x => ENNReal.ofReal (f x)).map exp) <
        ∞ ↔ φ₂ < -1) := by
  -- Change variables by `w = e^x`, then compare the upper tail with the integrable powers of `w`.
  intro c w₀ g
  obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, -, -, huniq, hc, hiff⟩ :=
    exists_roots_and_stationary_density_iff δ a₀ b₀ x₀ hδ hb₀
  have e₁ : ψ₁ = φ₁ := ((huniq φ₁ h₁).resolve_right fun h => by linarith).symm
  have e₂ : ψ₂ = φ₂ := ((huniq φ₂ h₂).resolve_left fun h => by linarith).symm
  rw [e₁, e₂] at hiff hc
  have hf' := (hiff f).1 hf
  have hw₀ : 0 < w₀ := exp_pos x₀
  -- `e^x g(e^x) = f(x)`: the two branches of `g` meet those of `f` at `x = x₀`.
  have hfg (x : ℝ) :
      ENNReal.ofReal (exp x) * ENNReal.ofReal (g (exp x)) = ENNReal.ofReal (f x) := by
    rw [← ENNReal.ofReal_mul (exp_pos x).le, hf']
    congr 1
    simp only [g, w₀, c, ite_eq_right (not_le.2 (exp_pos x)), exp_le_exp, ← exp_mul]
    split_ifs with hx
    · rw [show φ₁ * (x - x₀) = x + x₀ * -φ₁ + x * (φ₁ - 1) by ring, exp_add, exp_add]
      ring
    · rw [show φ₂ * (x - x₀) = x + x₀ * -φ₂ + x * (φ₂ - 1) by ring, exp_add, exp_add]
      ring
  have hlaw : (volume.withDensity fun x => ENNReal.ofReal (f x)).map exp =
      volume.withDensity fun w => ENNReal.ofReal (g w) :=
    map_exp_withDensity (fun w hw => by simp [g, hw]) hfg
  refine ⟨hlaw, ?_⟩
  have hgm : Measurable g := by
    refine Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic ?_ ?_) <;> fun_prop
  have hGm : Measurable fun w => ENNReal.ofReal (g w) := hgm.ennreal_ofReal
  rw [hlaw, lintegral_withDensity_eq_lintegral_mul _ hGm ENNReal.measurable_ofReal]
  set H : ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (g w) * ENNReal.ofReal w with hH
  change ∫⁻ w, H w < ∞ ↔ φ₂ < -1
  rw [← lintegral_add_compl H (measurableSet_Ioi (a := w₀)), ENNReal.add_lt_top]
  -- Below `w₀`, wealth times its density is at most `c₁ w₀^{φ₁}` on `(0, w₀]` and zero below.
  have hlow : ∫⁻ w in (Ioi w₀)ᶜ, H w < ∞ := by
    set K := ENNReal.ofReal (c * w₀ ^ (-φ₁) * w₀ ^ φ₁)
    calc ∫⁻ w in (Ioi w₀)ᶜ, H w
        ≤ ∫⁻ w in (Ioi w₀)ᶜ, (Ioc 0 w₀).indicator (fun _ => K) w := by
          refine setLIntegral_mono' measurableSet_Ioi.compl fun w hw => ?_
          have hw' : w ≤ w₀ := not_lt.1 hw
          by_cases hw0 : w ≤ 0
          · simp [H, g, hw0]
          · have hw0' : 0 < w := not_le.1 hw0
            rw [indicator_of_mem (show w ∈ Ioc 0 w₀ from ⟨hw0', hw'⟩)]
            simp only [H, g, ite_eq_right hw0, ite_eq_left hw']
            rw [← ENNReal.ofReal_mul
              (mul_pos (mul_pos hc (rpow_pos_of_pos hw₀ _)) (rpow_pos_of_pos hw0' _)).le]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [rpow_sub_one hw0'.ne', mul_assoc (c * w₀ ^ (-φ₁)), div_mul_cancel₀ _ hw0'.ne']
            exact mul_le_mul_of_nonneg_left (rpow_le_rpow hw0'.le hw' hφ₁.le)
              (mul_pos hc (rpow_pos_of_pos hw₀ _)).le
      _ ≤ ∫⁻ w, (Ioc 0 w₀).indicator (fun _ => K) w := setLIntegral_le_lintegral _ _
      _ = K * volume (Ioc 0 w₀) := by rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
      _ < ∞ := by
        rw [volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  -- Above `w₀`, wealth times its density is `c₂ w^{φ₂}`.
  have hupp : ∫⁻ w in Ioi w₀, H w = ∫⁻ w in Ioi w₀, ENNReal.ofReal (c * w₀ ^ (-φ₂) * w ^ φ₂) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw0 : 0 < w := hw₀.trans hw
    simp only [H, g, ite_eq_right (not_le.2 hw0), ite_eq_right (not_le.2 (show w₀ < w from hw))]
    rw [← ENNReal.ofReal_mul
        (mul_pos (mul_pos hc (rpow_pos_of_pos hw₀ _)) (rpow_pos_of_pos hw0 _)).le,
      rpow_sub_one hw0.ne', mul_assoc (c * w₀ ^ (-φ₂)), div_mul_cancel₀ _ hw0.ne']
  rw [hupp, and_iff_left hlow]
  have hc₂ : 0 < c * w₀ ^ (-φ₂) := mul_pos hc (rpow_pos_of_pos hw₀ _)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi w₀)] fun w => c * w₀ ^ (-φ₂) * w ^ φ₂ :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun w hw =>
      mul_nonneg hc₂.le (rpow_nonneg (hw₀.trans hw).le _))
  rw [← hasFiniteIntegral_iff_ofReal hnn, ← integrableOn_Ioi_rpow_iff hw₀]
  constructor
  · intro h
    have hint : IntegrableOn (fun w => c * w₀ ^ (-φ₂) * w ^ φ₂) (Ioi w₀) :=
      ⟨(by fun_prop : Measurable fun w : ℝ => c * w₀ ^ (-φ₂) * w ^ φ₂).aestronglyMeasurable, h⟩
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc₂.ne') _).1 hint
  · intro h
    exact (h.const_mul (c * w₀ ^ (-φ₂))).2

end Domains.Economics.LogWealth
