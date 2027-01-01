/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Counts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# From accumulated population to instantaneous counts

The integrating factor acts on the absolutely continuous occupation integral, not on the
jumping count. To recover a limit for each cumulative event count, first take limits on
individual grids, then let the grid spacing decrease to zero.
-/

open MeasureTheory Filter Set Topology Real
open scoped ENNReal

noncomputable section

namespace Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest

open BirthDeathTumourTree

local notation "Ω" => BirthDeathTumourTree.Noise

variable {s : ℕ → ℝ≥0∞} {w : Ω} {b d q r t L : ℝ}

/-- At positive total rate with locally finite births, the integrating factor gives the
accumulated population at any nonnegative time in terms of the roots and count errors. -/
public theorem LocallyFinite.integrating_factor (hf : LocallyFinite s b d w) (hg : 0 < b + d)
    (ht : 0 ≤ t) :
    exp (-(b - d) * t) * area s b d w t = ∫ u in (0 : ℝ)..t,
      exp (-(b - d) * u) * ((roots s u).ncard + (err s b d true w u - err s b d false w u)) := by
  let H := fun u ↦ exp (-(b - d) * u)
  have hH : AbsolutelyContinuousOnInterval H 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval (by unfold H; fun_prop)
  have hi := hf.integrable hg 0 t
  have hA : AbsolutelyContinuousOnInterval (area s b d w) 0 t :=
    hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have he := (hH.mul hA).integral_deriv_eq_sub
  simp only [Pi.mul_apply, show area s b d w 0 = 0 by simp [area], mul_zero, sub_zero] at he
  refine he.symm.trans (intervalIntegral.integral_congr_ae ?_)
  filter_upwards [hi.ae_hasDerivAt_integral] with u hu htu
  have h₁ : HasDerivAt (area s b d w) (size s b d w u) u :=
    hu (uIoc_subset_uIcc htu) 0 left_mem_uIcc
  have h₂ : HasDerivAt H (H u * (-(b - d) * 1)) u :=
    ((hasDerivAt_id' u).const_mul (-(b - d))).exp
  rw [uIoc_of_le ht] at htu
  rw [(h₂.mul h₁).deriv, ← hf.drift hg htu.1.le]
  unfold H
  ring

/-- Exponential normalization with a natural power of reciprocal time. -/
@[expose] public def scale (r : ℝ) (m : ℕ) (t : ℝ) : ℝ := t⁻¹ ^ m * exp (-r * t)

private theorem scale_anti (hr : 0 < r) (m : ℕ) {u v : ℝ} (hu : 0 < u) (h : u ≤ v) :
    scale r m v ≤ scale r m u := by
  have hv := hu.trans_le h
  unfold scale
  have hi : v⁻¹ ≤ u⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hu h
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hi _) (exp_le_exp.mpr (by nlinarith))
    (exp_pos _).le (by positivity)

private theorem scale_ratio (r : ℝ) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ scale r m x / scale r m (x + a)) atTop (𝓝 (exp (r * a))) := by
  have h : Tendsto (fun x : ℝ ↦ (1 + a / x) ^ m * exp (r * a)) atTop (𝓝 (exp (r * a))) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_id.const_div_atTop a)).pow m).mul_const (exp (r * a))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [scale, scale, mul_div_mul_comm, ← div_pow, ← exp_sub,
    show -r * x - -r * (x + a) = r * a by ring]
  congr 2
  field_simp

private theorem grid_bounds {f : ℝ → ℝ} {m : ℕ} (hr : 0 < r) (hf : Monotone f)
    (hn : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 < a)
    (hg : Tendsto (fun n : ℕ ↦ scale r m (n / a) * f (n / a)) atTop (𝓝 L)) :
    (∀ y, y < L / exp (r * a⁻¹) → ∀ᶠ x in atTop, y < scale r m x * f x) ∧
    (∀ y, exp (r * a⁻¹) * L < y → ∀ᶠ x in atTop, scale r m x * f x < y) := by
  let N := fun x : ℝ ↦ ⌊x * a⌋₊
  let u := fun x : ℝ ↦ (N x : ℝ) / a
  let v := fun x : ℝ ↦ ((N x + 1 : ℕ) : ℝ) / a
  have hN : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_id.atTop_mul_const ha)
  have hu : Tendsto u atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hN).atTop_div_const ha
  have h₁ : Tendsto (fun x ↦ scale r m (u x) * f (u x)) atTop (𝓝 L) := hg.comp hN
  have h₂ : Tendsto (fun x ↦ scale r m (v x) * f (v x)) atTop (𝓝 L) :=
    hg.comp ((tendsto_add_atTop_nat 1).comp hN)
  have h₃ : Tendsto (fun x ↦ scale r m (u x) / scale r m (v x)) atTop (𝓝 (exp (r * a⁻¹))) := by
    simpa only [Function.comp_def, v, Nat.cast_add, Nat.cast_one, add_div, one_div, u] using
      (scale_ratio r m (inv_pos.mpr ha)).comp hu
  have hb : ∀ᶠ x in atTop, 0 < u x ∧ u x ≤ x ∧ x ≤ v x := by
    filter_upwards [hu.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with x hx hx'
    refine ⟨hx, (div_le_iff₀ ha).mpr (Nat.floor_le (mul_nonneg hx'.le ha.le)), ?_⟩
    unfold v N
    rw [le_div_iff₀ ha, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  constructor
  · intro y hy
    filter_upwards [(h₁.div h₃ (exp_pos _).ne').eventually_const_lt hy, hb] with x h hx
    have hp : 0 < scale r m (u x) := by have := hx.1; unfold scale; positivity
    have hv : 0 < scale r m (v x) := by
      have := hx.1.trans_le (hx.2.1.trans hx.2.2)
      unfold scale; positivity
    apply h.trans_le
    simp only [Pi.div_apply, div_div_eq_mul_div]
    calc
      _ = scale r m (v x) * f (u x) := by field_simp
      _ ≤ _ := mul_le_mul (scale_anti hr m (hx.1.trans_le hx.2.1) hx.2.2) (hf hx.2.1)
        (hn _) (hv.le.trans (scale_anti hr m (hx.1.trans_le hx.2.1) hx.2.2))
  · intro y hy
    filter_upwards [(h₃.mul h₂).eventually_lt_const hy, hb] with x h hx
    have hv : 0 < scale r m (v x) := by
      have := hx.1.trans_le (hx.2.1.trans hx.2.2)
      unfold scale; positivity
    apply lt_of_le_of_lt _ h
    calc
      _ ≤ scale r m (u x) * f (v x) := mul_le_mul (scale_anti hr m hx.1 hx.2.1)
        (hf hx.2.2) (hn _) (by have := hx.1; unfold scale; positivity)
      _ = _ := by field_simp

private theorem squeeze_grids {f : ℝ → ℝ} {m : ℕ} (hr : 0 < r) (hf : Monotone f)
    (hn : ∀ x, 0 ≤ f x)
    (hg : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ scale r m (n / (j + 1 : ℝ)) * f (n / (j + 1 : ℝ)))
      atTop (𝓝 L)) : Tendsto (fun x ↦ scale r m x * f x) atTop (𝓝 L) := by
  have he : Tendsto (fun j : ℕ ↦ exp (r * (j + 1 : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hi : Tendsto (fun j : ℕ ↦ (j + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
      ((tendsto_inv_atTop_zero.comp hi).const_mul r)
  have h (j : ℕ) := grid_bounds hr hf hn (show 0 < (j + 1 : ℝ) by positivity) (hg j)
  refine tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨j, hj⟩ := ((tendsto_const_nhds.div he one_ne_zero).eventually_const_lt
      (show y < L / 1 by simpa)).exists
    exact (h j).1 y hj
  · obtain ⟨j, hj⟩ := ((he.mul_const L).eventually_lt_const (show 1 * L < y by simpa)).exists
    exact (h j).2 y hj

private theorem ended_limit (h : Good b d q r s w) (hg : 0 < b + d) (hq : 0 < q) (hr : 0 < r)
    (k : Bool) (m : ℕ) (ha : Tendsto (fun t ↦ scale r m t * area s b d w t) atTop (𝓝 L)) :
    Tendsto (fun t ↦ scale r m t * (ended s b d w k t).ncard) atTop (𝓝 (rate b d k * L)) := by
  have hf : LocallyFinite s b d w := h.finite hq
  apply squeeze_grids hr (hf.mono_ended k) (fun _ ↦ Nat.cast_nonneg _)
  intro j
  let u := fun n : ℕ ↦ (n : ℝ) / (j + 1 : ℝ)
  have hu : Tendsto u atTop atTop := tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  have he := ((tendsto_inv_atTop_zero.comp hu).pow m).mul ((h.2 k).2 j).tendsto_atTop_zero
  rw [mul_zero] at he
  have hi := he.add ((ha.comp hu).const_mul (rate b d k))
  rw [zero_add] at hi
  apply hi.congr'
  filter_upwards with n
  change (u n)⁻¹ ^ m * (exp (-r * u n) * err s b d k w (u n)) +
    rate b d k * (scale r m (u n) * area s b d w (u n)) = scale r m (u n) *
      (ended s b d w k (u n)).ncard
  rw [hf.error hg k (show 0 ≤ u n by unfold u; positivity), scale]
  ring

/-- At positive total rate on the sufficient event with positive discounts, if accumulated
population and immigration have limits `L` and `K` under the same normalization, then the
population has limit `K + (b - d) * L` under that normalization. -/
public theorem Good.size_limit (h : Good b d q r s w) (hg : 0 < b + d) (hq : 0 < q) (hr : 0 < r)
    (m : ℕ) {K : ℝ} (ha : Tendsto (fun t ↦ scale r m t * area s b d w t) atTop (𝓝 L))
    (hi : Tendsto (fun t ↦ scale r m t * (roots s t).ncard) atTop (𝓝 K)) :
    Tendsto (fun t ↦ scale r m t * size s b d w t) atTop (𝓝 (K + (b - d) * L)) := by
  have hf : LocallyFinite s b d w := h.finite hq
  have hp := ended_limit h hg hq hr true m ha
  have hd := ended_limit h hg hq hr false m ha
  rw [show K + (b - d) * L = K + rate b d true * L - rate b d false * L by
    simp [rate]; ring]
  apply ((hi.add hp).sub hd).congr'
  filter_upwards with t
  rw [hf.balance hg]
  ring

end Domains.Biology.CancerGenomics.TwoTypeBirthDeath.Forest
