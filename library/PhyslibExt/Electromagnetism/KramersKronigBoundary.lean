/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Electromagnetism.KramersKronigPrincipalValue
import Mathlib.Tactic.Linarith

/-!
# Real and imaginary parts of the joint principal value

Real and imaginary projections give the two full-line principal-value formulas.

## i. Overview

Each truncated interval stays away from the pole. Continuity there permits both
real-linear projections to commute with integration. The factor `iπ` fixes the
order and signs of the two real limits.

## ii. Key results

* `full_line` proves both full-line dispersion relations.
* `boundary_parity` extracts the even and odd traces from crossing symmetry.

## iii. Table of contents

* A. Truncation and projections
* B. Boundary identities

## iv. References

* ATLAS, `WantedExt.Physics.kramers_kronig`, task `af_e480caba60fc99952dcbf3d7`.
* [University of Rochester, *Unit 5-6: The Kramers-Kronig Relation*
  (PHY 415, Fall 2023, pp. 1–2, (5.6.6), (5.6.8)–(5.6.9))][rochester2023kk].
-/

open Complex Set MeasureTheory Filter
open scoped Real Topology Interval

namespace Electromagnetism.KramersKronig

variable {χ : ℂ → ℂ} {ω ε R : ℝ}

/-! ## A. Truncation and projections -/

/-- Scalar Hilbert kernel with the excision centered at the pole. -/
@[expose] public noncomputable def fullPV (f : ℝ → ℝ) (ω : ℝ) : ℝ × ℝ → ℝ :=
  fun p => (∫ x in -p.2..ω - p.1, f x / (x - ω)) + (∫ x in ω + p.1..p.2, f x / (x - ω))

/-- Independent cutoffs eventually meet any fixed inner and outer thresholds. -/
public lemma eventual_cutoffs {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ p in cutoffs, (0 < p.1 ∧ p.1 < a) ∧ b < p.2 :=
  (eventually_mem_nhdsWithin.and ((eventually_lt_nhds ha).filter_mono
    nhdsWithin_le_nhds)).prod_mk (eventually_gt_atTop b)

/-- Continuity suffices for every finite segment disjoint from the pole. -/
private lemma kernel_integrable (hc : ContinuousOn χ {z : ℂ | 0 ≤ z.im})
    {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Icc a b, x ≠ ω) :
    IntervalIntegrable (kernel χ ω) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (trace_continuous hc).continuousOn.div
    (continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
    (fun x hx => ofReal_ne_zero.mpr (sub_ne_zero.mpr (h x hx)))

/-- A real-linear observation may pass under the truncated integrals. -/
private lemma projected_value (hc : ContinuousOn χ {z : ℂ | 0 ≤ z.im}) (ω : ℝ)
    (L : ℂ →L[ℝ] ℝ)
    (hpv : Tendsto (fun p : ℝ × ℝ =>
      (∫ x in -p.2..ω - p.1, kernel χ ω x) + (∫ x in ω + p.1..p.2, kernel χ ω x))
      cutoffs (𝓝 (I * ((π : ℂ) * χ ω)))) :
    Tendsto (fun p : ℝ × ℝ =>
      (∫ x in -p.2..ω - p.1, L (kernel χ ω x)) + (∫ x in ω + p.1..p.2, L (kernel χ ω x)))
      cutoffs (𝓝 (L (I * ((π : ℂ) * χ ω)))) := by
  refine ((L.continuous.tendsto _).comp hpv).congr' ?_
  filter_upwards [eventual_cutoffs zero_lt_one (|ω| + 1)] with p h
  obtain ⟨⟨hε, hε'⟩, hR⟩ := h
  have h₁ : IntervalIntegrable (kernel χ ω) volume (-p.2) (ω - p.1) :=
    kernel_integrable hc (by linarith [neg_le_abs ω])
      (fun x hx => ne_of_lt (by linarith [hx.2]))
  have h₂ : IntervalIntegrable (kernel χ ω) volume (ω + p.1) p.2 :=
    kernel_integrable hc (by linarith [le_abs_self ω])
      (fun x hx => ne_of_gt (by linarith [hx.1]))
  simp only [Function.comp_apply, map_add, L.intervalIntegral_comp_comm h₁,
    L.intervalIntegral_comp_comm h₂]

/-! ## B. Boundary identities -/

/-- The full-line Hilbert-transform pair with the convention `x - ω`. -/
public lemma full_line
    (hd : DifferentiableOn ℂ χ {z : ℂ | 0 < z.im})
    (hc : ContinuousOn χ {z : ℂ | 0 ≤ z.im})
    (hdec : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ z : ℂ, 0 ≤ z.im → ‖χ z‖ ≤ C * (1 + ‖z‖) ^ (-α)) (ω : ℝ) :
    Tendsto (fullPV (fun x => (χ ↑x).im) ω) cutoffs (𝓝 (π * (χ ω).re)) ∧
    Tendsto (fullPV (fun x => (χ ↑x).re) ω) cutoffs (𝓝 (-π * (χ ω).im)) := by
  have hpv := principal_value hd hc hdec ω
  unfold fullPV
  constructor
  · simpa only [kernel, imCLM_apply, div_ofReal_im, I_mul_im, mul_re, ofReal_re,
      ofReal_im, zero_mul, sub_zero] using projected_value hc ω imCLM hpv
  · simpa only [kernel, reCLM_apply, div_ofReal_re, I_mul_re, mul_im, ofReal_re,
      ofReal_im, zero_mul, add_zero, neg_mul] using projected_value hc ω reCLM hpv

/-- Crossing symmetry forces an even real trace and an odd imaginary trace. -/
public lemma boundary_parity (hx : ∀ z : ℂ, 0 ≤ z.im → χ (-star z) = star (χ z)) (x : ℝ) :
    (χ (↑(-x))).re = (χ ↑x).re ∧ (χ (↑(-x))).im = -(χ ↑x).im := by
  have h := hx x (by simp)
  rw [star_def, conj_ofReal] at h
  rw [ofReal_neg, h, conj_re, conj_im]
  exact ⟨rfl, rfl⟩

end Electromagnetism.KramersKronig
