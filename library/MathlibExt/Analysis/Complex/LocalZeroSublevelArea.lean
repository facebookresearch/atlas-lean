/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Area of a small sublevel set at an isolated complex zero -/

public section

open Set Filter Metric MeasureTheory
open scoped Topology

namespace Complex

private lemma area_rescaled_ball (a : ℂ) {t d : ℝ} (ht : 0 < t) (hd : 0 < d) :
    volume.real (ball a (t / d)) / t ^ 2 = Real.pi / d ^ 2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (div_pos ht hd).le, ENNReal.coe_toReal, NNReal.coe_real_pi]
  field_simp

-- A continuous positive factor changes the radius of a small disk by its reciprocal, to
-- first order. The initial lower bound prevents remote points in the chosen disk from entering.
private lemma area_local_product {a : ℂ} {W : ℂ → ℝ} (hw : ContinuousAt W a) (hp : 0 < W a) :
    ∃ R > 0, ∀ ρ ∈ Ioc 0 R, Tendsto (fun t : ℝ =>
      volume.real (ball a ρ ∩ {z | dist z a * W z < t}) / t ^ 2) (𝓝[>] 0)
        (𝓝 (Real.pi / W a ^ 2)) := by
  obtain ⟨R, hR, hcoarse⟩ := Metric.eventually_nhds_iff.mp
    (hw.tendsto.eventually_const_lt (show W a / 2 < W a by linarith))
  refine ⟨R, hR, fun ρ hρ => tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro l hl
    have hc : ContinuousAt (fun u : ℝ => Real.pi / u ^ 2) (W a) := by fun_prop (disch := positivity)
    have hU : ∀ᶠ u in 𝓝[>] (W a), l < Real.pi / u ^ 2 :=
      (hc.tendsto.eventually_const_lt hl).filter_mono nhdsWithin_le_nhds
    have hu₀ : ∀ᶠ u in 𝓝[>] (W a), W a < u := self_mem_nhdsWithin
    obtain ⟨u, hu, hlu⟩ := (hu₀.and hU).exists
    have hup : 0 < u := hp.trans hu
    obtain ⟨r, hr, hgood⟩ := Metric.eventually_nhds_iff.mp (hw.tendsto.eventually_lt_const hu)
    have hcut : 0 < min r ρ * u := mul_pos (lt_min hr hρ.1) hup
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hcut).filter_mono nhdsWithin_le_nhds] with t ht ht'
    have hsub : ball a (t / u) ⊆ ball a ρ ∩ {z | dist z a * W z < t} := by
      intro z hz
      have hd : dist z a < min r ρ := (mem_ball.mp hz).trans ((div_lt_iff₀ hup).mpr ht')
      refine ⟨hd.trans_le (min_le_right _ _), ?_⟩
      have hW := hgood (hd.trans_le (min_le_left _ _))
      exact (mul_le_mul_of_nonneg_left hW.le dist_nonneg).trans_lt ((lt_div_iff₀ hup).mp hz)
    have hv := measureReal_mono (μ := volume) hsub
      (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
    exact hlu.trans_le ((area_rescaled_ball a ht hup) ▸ div_le_div_of_nonneg_right hv (sq_nonneg t))
  · intro l hl
    have hc : ContinuousAt (fun u : ℝ => Real.pi / u ^ 2) (W a) := by fun_prop (disch := positivity)
    have hL : ∀ᶠ u in 𝓝[<] (W a), 0 < u ∧ Real.pi / u ^ 2 < l :=
      ((eventually_gt_nhds hp).and (hc.tendsto.eventually_lt_const hl)).filter_mono
        nhdsWithin_le_nhds
    have hu₀ : ∀ᶠ u in 𝓝[<] (W a), u < W a := self_mem_nhdsWithin
    obtain ⟨u, hu, hup, hul⟩ := (hu₀.and hL).exists
    obtain ⟨r, hr, hgood⟩ := Metric.eventually_nhds_iff.mp (hw.tendsto.eventually_const_lt hu)
    have hcut := mul_pos hr (half_pos hp)
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hcut).filter_mono nhdsWithin_le_nhds] with t ht ht'
    have hsub : ball a ρ ∩ {z | dist z a * W z < t} ⊆ ball a (t / u) := by
      rintro z ⟨hz, he⟩
      have hzR := (mem_ball.mp hz).trans_le hρ.2
      have h₁ := mul_le_mul_of_nonneg_left (hcoarse hzR).le (show 0 ≤ dist z a from dist_nonneg)
      have h₂ : dist z a < r :=
        lt_of_mul_lt_mul_right (h₁.trans_lt (he.trans ht')) (half_pos hp).le
      exact (lt_div_iff₀ hup).mpr <|
        (mul_le_mul_of_nonneg_left (hgood h₂).le dist_nonneg).trans_lt he
    have hv := div_le_div_of_nonneg_right (measureReal_mono (μ := volume) hsub) (sq_nonneg t)
    rw [area_rescaled_ball a ht hup] at hv
    exact hv.trans_lt hul

/-- **Area asymptotic at a complex zero of finite order.** Let $f$ be analytic near $a\in\mathbb C$
and have a zero of order $m>0$ there. Let $c$ be the first nonzero coefficient of its expansion at
$a$. There exists $R>0$ such that for every $0<\rho\le R$, the planar area of
$\{z:|z-a|<\rho,\ |f(z)|<t^m\}$ divided by $t^2$ tends to $\pi/|c|^{2/m}$ as $t\downarrow0$.

Source: proved here. Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf),
v6.3, §11.5, Exercise 11.5.3, p. 171, asks for the isolated-zero alternative for analytic
functions. The local sublevel area and its leading constant are derived here. -/
theorem tendsto_area_sublevel_at_zero {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    {m : ℕ} (hm : 0 < m) (ho : analyticOrderAt f a = m) :
    ∃ R > 0, ∀ ρ ∈ Ioc 0 R, Tendsto (fun t : ℝ =>
      volume.real (ball a ρ ∩ {z | ‖f z‖ < t ^ m}) / t ^ 2) (𝓝[>] 0)
        (𝓝 (Real.pi / (‖meromorphicTrailingCoeffAt f a‖ ^ (m : ℝ)⁻¹) ^ 2)) := by
  obtain ⟨g, hg, hg₀, he⟩ := hf.analyticOrderAt_eq_natCast.mp ho
  have hcoef := hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := (m : ℤ)) hg₀
    (by filter_upwards [he.filter_mono nhdsWithin_le_nhds] with z hz; simpa using hz)
  rw [hcoef]
  let W (z : ℂ) := ‖g z‖ ^ (m : ℝ)⁻¹
  have hW : ContinuousAt W a := hg.continuousAt.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hg₀))
  obtain ⟨R, hR, hlim⟩ := area_local_product hW (Real.rpow_pos_of_pos (norm_pos_iff.mpr hg₀) _)
  obtain ⟨r, hr, hrEq⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min r R, lt_min hr hR, fun ρ hρ => ?_⟩
  apply (hlim ρ ⟨hρ.1, hρ.2.trans (min_le_right _ _)⟩).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  congr 2; ext z
  apply and_congr_right; intro hz
  have h := hrEq ((mem_ball.mp hz).trans_le (hρ.2.trans (min_le_left _ _)))
  change dist z a * W z < t ↔ ‖f z‖ < t ^ m
  rw [h, smul_eq_mul, norm_mul, norm_pow, ← dist_eq_norm]
  have hw : 0 ≤ W z := Real.rpow_nonneg (norm_nonneg _) _
  rw [← pow_lt_pow_iff_left₀ (mul_nonneg dist_nonneg hw) (show 0 ≤ t from le_of_lt ht) hm.ne',
    mul_pow, Real.rpow_inv_natCast_pow (norm_nonneg _) hm.ne']

end Complex
