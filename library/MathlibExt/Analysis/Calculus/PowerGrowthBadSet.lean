/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Power-growth exceptional sets

This file proves that the points where a positive monotone real function grows at least as fast
as a fixed power greater than one form a set of finite Lebesgue measure.
-/

@[expose] public section

namespace Real

open Filter MeasureTheory Set
open scoped ENNReal Interval

/-- **Power-growth exceptional set.** For a function $h : \mathbb{R} \to \mathbb{R}$ and real
numbers $p$ and $x_0$, this is the set of real numbers $x \ge x_0$ such that
$h(x)^p \le h'(x)$, where $h(x)^p$ is the real power and $h'(x)$ is the derivative of $h$ at
$x$, taken to be $0$ where $h$ is not differentiable. -/
def powerGrowthBadSet (h : ℝ → ℝ) (p x₀ : ℝ) : Set ℝ :=
  {x | x₀ ≤ x ∧ h x ^ p ≤ deriv h x}

/-- **Finite measure of the power-growth exceptional set under positivity and monotonicity
hypotheses.** Let $p > 1$ and $x_0$ be real numbers, and let $h : \mathbb{R} \to \mathbb{R}$ be
nondecreasing on $[x_0, \infty)$ with $h(x_0) > 0$, so that $h(x) > 0$ for all $x \ge x_0$. Then
the power-growth exceptional set of $h$, the set of $x \ge x_0$ with $h(x)^p \le h'(x)$, has
finite Lebesgue measure.

No differentiability of $h$ is assumed; $h'(x)$ is taken to be $0$ where $h$ is not
differentiable. The case of a continuously differentiable $h$ that is positive on all of
$[x_0, \infty)$ is a special case. -/
theorem volume_powerGrowthBadSet_lt_top
    (h : ℝ → ℝ) {p x₀ : ℝ} (hp : 1 < p)
    (hpos : 0 < h x₀)
    (hmono : MonotoneOn h (Ici x₀)) :
    volume (powerGrowthBadSet h p x₀) < ∞ := by
  have hpos_ge : ∀ x, x₀ ≤ x → 0 < h x := fun x hx =>
    hpos.trans_le (hmono (Set.mem_Ici.mpr le_rfl) hx hx)
  let H : ℝ → ℝ := fun x ↦ h x ^ (1 - p) / (1 - p)
  let C : ℝ := -H x₀
  have hdenom : 1 - p < 0 := sub_neg.mpr hp
  have hHmono : MonotoneOn H (Ici x₀) := by
    intro x hx y hy hxy
    have hxpos := hpos_ge x hx
    have hle : h x ≤ h y := hmono hx hy hxy
    exact div_le_div_of_nonpos_of_le hdenom.le
      (Real.rpow_le_rpow_of_nonpos hxpos hle hdenom.le)
  have hderivH_nonneg {x : ℝ} (hx : x₀ < x) : 0 ≤ deriv H x := by
    have hnhds : Ici x₀ ∈ nhds x :=
      mem_of_superset (Ioi_mem_nhds hx) Ioi_subset_Ici_self
    rw [← derivWithin_of_mem_nhds hnhds]
    exact hHmono.derivWithin_nonneg
  have hbad_deriv {x : ℝ} (hx : x ∈ powerGrowthBadSet h p x₀) : 1 ≤ deriv H x := by
    have hhx : 0 < h x := hpos_ge x hx.1
    have hrpow_pos : 0 < h x ^ p := Real.rpow_pos_of_pos hhx p
    have hdpos : 0 < deriv h x := hrpow_pos.trans_le hx.2
    have hdx : DifferentiableAt ℝ h x := by
      by_contra hnd
      rw [deriv_zero_of_not_differentiableAt hnd] at hdpos
      exact lt_irrefl _ hdpos
    have hpne : 1 - p ≠ 0 := hdenom.ne
    have hbase := (hdx.hasDerivAt.rpow_const (p := 1 - p) (Or.inl hhx.ne')).div_const
      (1 - p)
    have hcoeff :
        deriv h x * (1 - p) * h x ^ (1 - p - 1) / (1 - p) =
          deriv h x / h x ^ p := by
      rw [show 1 - p - 1 = -p by ring, Real.rpow_neg hhx.le]
      field_simp [hpne, hrpow_pos.ne']
    rw [hcoeff] at hbase
    have hH : HasDerivAt H (deriv h x / h x ^ p) x := by simpa only [H] using hbase
    rw [hH.deriv]
    exact (le_div_iff₀ hrpow_pos).2 (by simpa using hx.2)
  have hfinite_section (b : ℝ) :
      volume (powerGrowthBadSet h p x₀ ∩ Icc x₀ b) ≤ ENNReal.ofReal C := by
    by_cases hxb : x₀ ≤ b
    · have hHmono' : MonotoneOn H (uIcc x₀ b) :=
        hHmono.mono (by rw [uIcc_of_le hxb]; exact Icc_subset_Ici_self)
      have hqint : IntervalIntegrable (deriv H) volume x₀ b :=
        hHmono'.intervalIntegrable_deriv
      have hqint_Ioc : IntegrableOn (deriv H) (Ioc x₀ b) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hxb).mp hqint
      have hindicator : Integrable ((Ioc x₀ b).indicator (deriv H)) volume :=
        hqint_Ioc.integrable_indicator measurableSet_Ioc
      have hindicator_nonneg :
          0 ≤ᵐ[volume] (Ioc x₀ b).indicator (deriv H) := by
        filter_upwards with x
        by_cases hx : x ∈ Ioc x₀ b
        · rw [indicator_of_mem hx]
          exact hderivH_nonneg hx.1
        · simp [Set.indicator_of_notMem hx]
      have hone_le (x : ℝ)
          (hx : x ∈ powerGrowthBadSet h p x₀ ∩ Ioc x₀ b) :
          1 ≤ (Ioc x₀ b).indicator (deriv H) x := by
        rw [indicator_of_mem hx.2]
        exact hbad_deriv hx.1
      have hmeasure_Ioc :
          volume (powerGrowthBadSet h p x₀ ∩ Ioc x₀ b) ≤
            ENNReal.ofReal (∫ x, (Ioc x₀ b).indicator (deriv H) x) :=
        hindicator.measure_le_integral hindicator_nonneg hone_le
      have hintegral_le : ∫ x in x₀..b, deriv H x ≤ C := by
        have hmem := hHmono'.intervalIntegral_deriv_mem_uIcc
        have hHb : H b ≤ 0 := by
          change h b ^ (1 - p) / (1 - p) ≤ 0
          exact div_nonpos_of_nonneg_of_nonpos
            (Real.rpow_nonneg (hpos_ge b hxb).le (1 - p)) hdenom.le
        have hup : ∫ x in x₀..b, deriv H x ≤ max 0 (H b - H x₀) :=
          (Set.mem_uIcc.mp hmem).elim (fun h => h.2.trans (le_max_right _ _))
            (fun h => h.2.trans (le_max_left _ _))
        have hC : 0 ≤ C := by
          change 0 ≤ -(h x₀ ^ (1 - p) / (1 - p))
          have := div_nonpos_of_nonneg_of_nonpos
            (Real.rpow_nonneg hpos.le (1 - p)) hdenom.le
          linarith
        refine hup.trans (max_le hC ?_)
        change H b - H x₀ ≤ -H x₀
        linarith
      have hmeasure_Icc :
          volume (powerGrowthBadSet h p x₀ ∩ Icc x₀ b) ≤
            volume (powerGrowthBadSet h p x₀ ∩ Ioc x₀ b) := by
        calc
          volume (powerGrowthBadSet h p x₀ ∩ Icc x₀ b) ≤
              volume ((powerGrowthBadSet h p x₀ ∩ Ioc x₀ b) ∪ {x₀}) :=
            measure_mono fun x hx ↦ by
              by_cases hxx₀ : x = x₀
              · exact Or.inr hxx₀
              · exact Or.inl ⟨hx.1, lt_of_le_of_ne hx.2.1 (Ne.symm hxx₀), hx.2.2⟩
          _ ≤ volume (powerGrowthBadSet h p x₀ ∩ Ioc x₀ b) + volume ({x₀} : Set ℝ) :=
            measure_union_le _ _
          _ = volume (powerGrowthBadSet h p x₀ ∩ Ioc x₀ b) := by simp
      refine hmeasure_Icc.trans (hmeasure_Ioc.trans ?_)
      rw [integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le hxb]
      exact ENNReal.ofReal_le_ofReal hintegral_le
    · have hempty : Icc x₀ b = ∅ := Icc_eq_empty hxb
      simp [hempty]
  have hsections_mono :
      Monotone (fun b : ℝ ↦ powerGrowthBadSet h p x₀ ∩ Icc x₀ b) := by
    intro a b hab x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans hab⟩
  have hsections_union :
      (⋃ b : ℝ, powerGrowthBadSet h p x₀ ∩ Icc x₀ b) =
        powerGrowthBadSet h p x₀ := by
    ext x
    constructor
    · intro hx
      rw [Set.mem_iUnion] at hx
      rcases hx with ⟨b, hx⟩
      exact hx.1
    · intro hx
      rw [Set.mem_iUnion]
      exact ⟨x, ⟨hx, hx.1, le_rfl⟩⟩
  rw [← hsections_union, hsections_mono.measure_iUnion]
  exact lt_of_le_of_lt (iSup_le hfinite_section) (by simp)

end Real
