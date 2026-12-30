/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.LocalZeroSublevelArea
import Mathlib.Tactic.NormNum

open Set Filter Metric MeasureTheory
open scoped Topology

-- Lebl II, Exercise 11.5.3: express the isolated-zero alternative on disks centered at a.
example {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (_hfa : f a = 0) :
    ∃ r > 0, ball a r ⊆ U ∧ ((∀ z ∈ ball a r, f z = 0) ∨
      ∀ z ∈ ball a r, z ≠ a → f z ≠ 0) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  rcases (hf a ha).eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · obtain ⟨s, hs, hzero⟩ := Metric.eventually_nhds_iff.mp hz
    exact ⟨min r s, lt_min hr hs, (ball_subset_ball (min_le_left _ _)).trans hball,
      Or.inl (fun _ hx => hzero (hx.trans_le (min_le_right _ _)))⟩
  · obtain ⟨s, hs, hne⟩ := Metric.mem_nhdsWithin_iff.mp hn
    exact ⟨min r s, lt_min hr hs, (ball_subset_ball (min_le_left _ _)).trans hball,
      Or.inr (fun _ hx hx' => hne ⟨ball_subset_ball (min_le_right _ _) hx, hx'⟩)⟩

-- A translated double zero with nonconstant factor and a second zero away from the center:
-- the constant in the local area law is π/4, independent of the translated center.
example (a : ℂ) : ∃ R > 0, ∀ ρ ∈ Ioc 0 R, Tendsto (fun t : ℝ =>
    volume.real (ball a ρ ∩ {z | ‖(z - a) ^ 2 * (4 + (z - a))‖ < t ^ 2}) / t ^ 2)
      (𝓝[>] 0) (𝓝 (Real.pi / 4)) := by
  let g (z : ℂ) := 4 + (z - a)
  let f (z : ℂ) := (z - a) ^ 2 * g z
  have hg : AnalyticAt ℂ g a := by dsimp [g]; fun_prop
  have h₀ : g a ≠ 0 := by simp [g]
  have hf : AnalyticAt ℂ f a := by dsimp [f, g]; fun_prop
  have ho : analyticOrderAt f a = (2 : ℕ) :=
    hf.analyticOrderAt_eq_natCast.mpr ⟨g, hg, h₀, Eventually.of_forall fun _ => rfl⟩
  have hcoef : meromorphicTrailingCoeffAt f a = g a :=
    hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE (n := (2 : ℕ)) h₀
      (Eventually.of_forall fun z => by simp [f, smul_eq_mul])
  have h := Complex.tendsto_area_sublevel_at_zero hf (by decide : 0 < 2) ho
  rw [hcoef] at h
  simpa [f, g, ← one_div, ← Real.sqrt_eq_rpow] using h

-- The other branch of the exercise behaves differently: the zero function fills the whole
-- disk for every positive threshold, so the normalized area diverges instead.
example (a : ℂ) (m : ℕ) : Tendsto (fun t : ℝ =>
    volume.real (ball a 1 ∩ {z : ℂ | ‖(0 : ℂ → ℂ) z‖ < t ^ m}) / t ^ 2) (𝓝[>] 0) atTop := by
  have h := Tendsto.const_mul_atTop Real.pi_pos <|
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [show 0 < t ^ m from pow_pos ht _, measureReal_def, Complex.volume_ball,
    NNReal.coe_real_pi, div_eq_mul_inv, inv_pow]
