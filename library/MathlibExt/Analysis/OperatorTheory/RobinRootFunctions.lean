/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-! # Ranges of the Robin root functions -/

public section

open Filter Set Topology
open Real

namespace MathlibExt.Analysis.OperatorTheory

private theorem tanh_pos_of_pos {z : ℝ} (hz : 0 < z) : 0 < tanh z := by
  simpa only [tanh_zero] using strictMono_tanh hz

private theorem strictMonoOn_div_tanh
    (hc : ContinuousOn (fun z : ℝ ↦ z / tanh z) (Ioi 0)) :
    StrictMonoOn (fun z : ℝ ↦ z / tanh z) (Ioi 0) := by
  have heq : (fun z : ℝ ↦ z / tanh z) = fun z ↦ z * cosh z / sinh z := by
    funext z
    rw [tanh_eq_sinh_div_cosh, div_div_eq_mul_div]
  rw [heq] at hc ⊢
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hc ?_
  intro z hz
  rw [interior_Ioi] at hz
  have hs := sinh_pos_iff.mpr hz
  have hd := ((hasDerivAt_id z).mul (hasDerivAt_cosh z)).div (hasDerivAt_sinh z) hs.ne'
  change 0 < deriv (id * cosh / sinh) z
  rw [hd.deriv]
  apply div_pos _ (pow_pos hs 2)
  have h : 2 * z < sinh (2 * z) := self_lt_sinh_iff.mpr (mul_pos zero_lt_two hz)
  rw [sinh_two_mul] at h
  have hsq := congrArg (z * ·) (cosh_sq_sub_sinh_sq z)
  change 0 < (1 * cosh z + z * sinh z) * sinh z - z * cosh z * cosh z
  nlinarith only [h, hsq]

private theorem image_Ioi_of_endpoints {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn f (Ioi 0)) (hm : StrictMonoOn f (Ioi 0))
    (h₀ : Tendsto f (𝓝[>] 0) (𝓝 a)) (htop : Tendsto f atTop atTop) :
    f '' Ioi 0 = Ioi a := by
  have hmem : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hlower {x : ℝ} (hx : 0 < x) : a ≤ f x := by
    apply le_of_tendsto h₀
    filter_upwards [hmem, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx)] with y hy hyx
    exact (hm hy hx hyx).le
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (hlower (half_pos hx)).trans_lt (hm (half_pos hx) hx (half_lt_self hx))
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := (hmem.and (h₀.eventually (Iio_mem_nhds hy))).exists
    obtain ⟨z, hxz, hyz⟩ := ((eventually_ge_atTop x).and (htop.eventually_ge_atTop y)).exists
    obtain ⟨w, hw, rfl⟩ :=
      intermediate_value_Icc hxz (hc.mono fun _ hw ↦ hx.trans_le hw.1) ⟨hxy.le, hyz⟩
    exact ⟨w, hx.trans_le hw.1, rfl⟩

/-- On the positive reals, `z ↦ z * tanh z` and `z ↦ z / tanh z` (that is, `z * coth z`)
are strictly increasing with ranges `(0, ∞)` and `(1, ∞)`, respectively. The lower endpoints are
not attained: the two functions tend to `0` and `1`, respectively, from the right at `0`, and
both tend to `+∞` at `+∞`.

Source: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, snapshot of
7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 4.A, pp. 168–169,
monotonicity and lower limiting values after (4.A.36)–(4.A.37), followed by the two
positive-root criteria. -/
theorem robin_root_functions :
    StrictMonoOn (fun z : ℝ ↦ z * tanh z) (Ioi 0) ∧
    StrictMonoOn (fun z : ℝ ↦ z / tanh z) (Ioi 0) ∧
    (fun z : ℝ ↦ z * tanh z) '' Ioi 0 = Ioi 0 ∧
    (fun z : ℝ ↦ z / tanh z) '' Ioi 0 = Ioi 1 ∧
    Tendsto (fun z : ℝ ↦ z * tanh z) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun z : ℝ ↦ z / tanh z) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun z : ℝ ↦ z * tanh z) atTop atTop ∧
    Tendsto (fun z : ℝ ↦ z / tanh z) atTop atTop := by
  have hc : Continuous tanh := (contDiff_tanh (n := 0)).continuous
  have hmul : Continuous (fun z : ℝ ↦ z * tanh z) := continuous_id.mul hc
  have hdiv : ContinuousOn (fun z : ℝ ↦ z / tanh z) (Ioi 0) :=
    continuous_id.continuousOn.div hc.continuousOn fun _ hz ↦ (tanh_pos_of_pos hz).ne'
  have hm₁ : StrictMonoOn (fun z : ℝ ↦ z * tanh z) (Ioi 0) := by
    intro x hx y hy hxy
    calc
      x * tanh x < y * tanh x := mul_lt_mul_of_pos_right hxy (tanh_pos_of_pos hx)
      _ ≤ y * tanh y := mul_le_mul_of_nonneg_left (strictMono_tanh.monotone hxy.le) hy.le
  have hm₂ := strictMonoOn_div_tanh hdiv
  have h₀₁ : Tendsto (fun z : ℝ ↦ z * tanh z) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousWithinAt (fun z : ℝ ↦ z * tanh z) (Ioi 0) 0 :=
      hmul.continuousAt.continuousWithinAt
    simpa only [zero_mul] using h.tendsto
  have h₀₂ : Tendsto (fun z : ℝ ↦ z / tanh z) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (fun z : ℝ ↦ tanh z / z) (𝓝[>] 0) (𝓝 1) := by
      simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_tanh 0).tendsto_slope_zero_right
    simpa only [inv_div, inv_one] using h.inv₀ one_ne_zero
  have htop₁ : Tendsto (fun z : ℝ ↦ z * tanh z) atTop atTop :=
    tendsto_id.atTop_mul_pos zero_lt_one tendsto_tanh_atTop
  have htop₂ : Tendsto (fun z : ℝ ↦ z / tanh z) atTop atTop := by
    simpa only [div_eq_mul_inv, id_eq] using
      tendsto_id.atTop_mul_pos (inv_pos.mpr zero_lt_one) (tendsto_tanh_atTop.inv₀ one_ne_zero)
  exact ⟨hm₁, hm₂, image_Ioi_of_endpoints hmul.continuousOn hm₁ h₀₁ htop₁,
    image_Ioi_of_endpoints hdiv hm₂ h₀₂ htop₂, h₀₁, h₀₂, htop₁, htop₂⟩

end MathlibExt.Analysis.OperatorTheory
