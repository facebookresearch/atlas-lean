/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.RealNumbers.AsymptoticShiftDrift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # One-sided control, asymptotic drift and the single-period obstruction -/

open Filter Set Topology Metric Real

namespace AsymptoticShiftDriftTest

-- Jiří Lebl, Basic Analysis I, v6.3, §3.2, Exercise 3.2.15, p. 128, https://www.jirka.org/ra/.
-- Reverse x and y to obtain the other side; g need not be even or nonnegative everywhere.
example {f g : ℝ → ℝ} (hg : Continuous g) (h₀ : g 0 = 0)
    (h : ∀ x y, f x - f y ≤ g (x - y)) : Continuous f := by
  apply UniformContinuous.continuous
  apply Metric.uniformContinuous_iff.mpr; intro ε hε
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) ε hε
  refine ⟨δ,hδ,fun {x y} hxy ↦ ?_⟩
  have small {z : ℝ} (hz : |z| < δ) : g z < ε := by
    have hh := H (show dist z 0 < δ by simpa [Real.dist_eq] using hz)
    rw [h₀, Real.dist_eq, sub_zero] at hh; exact (le_abs_self _).trans_lt hh
  rw [Real.dist_eq] at hxy
  have hx := small (z := x-y) hxy
  have hy := small (z := y-x) (by simpa only [abs_sub_comm y x] using hxy)
  exact abs_lt.mpr ⟨by linarith [h y x], (h x y).trans_lt hx⟩

private lemma abs_inc (h : ℝ) : Tendsto (fun x : ℝ ↦ |x + h| - |x|) atTop (𝓝 h) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (max 0 (-h))] with x hx
  rw [abs_of_nonneg (by linarith [(le_max_right 0 (-h)).trans hx] : 0 ≤ x + h),
    abs_of_nonneg ((le_max_left ..).trans hx)]; ring

private lemma uc_abs : UniformContinuous (fun x : ℝ ↦ |x|) := uniformContinuous_norm

-- Absolute value is not affine on the line, but its drift at positive infinity has slope 1.
example : (shiftLimitSubgroup (fun x : ℝ ↦ |x|)) = ⊤ ∧
    ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun x h : ℝ ↦ |x + h| - |x|) id atTop K := by
  have hall : shiftLimitSubgroup (fun x : ℝ ↦ |x|) = ⊤ := top_unique (fun h _ ↦ ⟨h,abs_inc h⟩)
  have hd : Dense (shiftLimitSubgroup (fun x : ℝ ↦ |x|) : Set ℝ) := by simp [hall]
  obtain ⟨v,H,_⟩ := existsUnique_compact_shift_drift uc_abs hd
  have hv := tendsto_nhds_unique ((H {1} isCompact_singleton).tendsto_at (mem_singleton 1))
    (abs_inc 1)
  simp only [one_smul] at hv
  refine ⟨hall, fun K hK ↦ ?_⟩
  change TendstoUniformlyOn (fun x h : ℝ ↦ |x + h| - |x|) (fun h ↦ h) atTop K
  simpa only [hv, smul_eq_mul, mul_one] using H K hK

-- The compact-shift conclusion cannot be strengthened to uniformity over the whole line:
-- at h=−2x the increment vanishes for every positive base point x, but the linear drift does not.
example : ¬ TendstoUniformly (fun x h : ℝ ↦ |x + h| - |x|) id atTop := by
  intro H
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendstoUniformly_iff.mp H 1 zero_lt_one)
  let x := max N 1
  have h := hN x (le_max_left ..) (-2*x)
  have hx : 1 ≤ x := le_max_right ..
  rw [Real.dist_eq, id_eq, show x + -2*x = -x by ring, abs_neg, sub_self, sub_zero] at h
  linarith [neg_le_abs (-2*x)]

-- Two incommensurable observed increments impose an exact compatibility relation on their limits.
example {f : ℝ → ℝ} (hf : UniformContinuous f) {A B : ℝ}
    (ha : Tendsto (fun x ↦ f (x + √2) - f x) atTop (𝓝 A))
    (hb : Tendsto (fun x ↦ f (x + 1) - f x) atTop (𝓝 B)) : A = √2 * B := by
  obtain ⟨v,hA,hB,_⟩ := compact_shift_drift_of_irrational_ratio hf
    (by simpa using irrational_sqrt_two : Irrational (√2 / 1)) ha hb
  simpa [hB, smul_eq_mul] using hA

-- Cosine supplies a proper nonzero lattice case. The full-period increment vanishes; the
-- half-period increment has opposite values along two translates of the full-period progression.
example : (2*π : ℝ) ∈ shiftLimitSubgroup cos ∧ π ∉ shiftLimitSubgroup cos ∧
    ∃ p : ℝ, shiftLimitSubgroup cos = AddSubgroup.zmultiples p := by
  have hfull : (2*π : ℝ) ∈ shiftLimitSubgroup cos := by
    refine ⟨0, ?_⟩
    simpa only [cos_periodic _, sub_self] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
  have hhalf : π ∉ shiftLimitSubgroup cos := by
    rintro ⟨v,hv⟩
    have hT : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2*π)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    have val (a : ℝ) : -cos a - cos a = v := by
      have H := hv.comp (tendsto_atTop_add_const_left atTop a hT)
      have hh : Tendsto (fun _ : ℕ ↦ -cos a - cos a) atTop (𝓝 v) := by
        simpa only [Function.comp_def, cos_add_pi, cos_periodic.nat_mul _ _] using H
      exact tendsto_nhds_unique tendsto_const_nhds hh
    have h₁ := val 0; have h₂ := val π; rw [cos_zero] at h₁; rw [cos_pi] at h₂; linarith
  exact ⟨hfull, hhalf, (shiftLimitSubgroup_eq_top_or_zmultiples lipschitzWith_cos.uniformContinuous)
    |>.resolve_left (fun he ↦ hhalf (he ▸ AddSubgroup.mem_top π))⟩

-- No irrational pair is necessary: all the tested shifts here are rational. Their
-- subgroup contains arbitrarily small positive shifts, so it is dense.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
    (hf : UniformContinuous f) (h : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ∈ shiftLimitSubgroup f) :
    ∃! v : E, ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun x t ↦ f (x + t) - f x) (fun t ↦ t • v) atTop K := by
  apply existsUnique_compact_shift_drift hf
  apply AddSubgroup.dense_of_not_isolated_zero; intro ε hε
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).exists
  exact ⟨_, h n, by positivity, hn⟩

-- The individual limits at the approximating shifts need not be specified, or their
-- convergence separately assumed, to obtain existence at the limiting shift.
example {f : ℝ → ℝ} (hf : UniformContinuous f) {h : ℕ → ℝ} {a : ℝ}
    (ha : Tendsto h atTop (𝓝 a)) (hs : ∀ n, h n ∈ shiftLimitSubgroup f) :
    ∃ A : ℝ, Tendsto (fun x ↦ f (x + a) - f x) atTop (𝓝 A) :=
  (isClosed_shiftLimitSubgroup hf).mem_of_tendsto ha (Eventually.of_forall hs)

end AsymptoticShiftDriftTest
