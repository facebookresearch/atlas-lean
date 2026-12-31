/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Electromagnetism.KramersKronigHalfLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Static susceptibility of a passive response

The passive static sum rule follows from the limit of integrals over positive windows.

## i. Overview

The positive windows eventually cover every positive frequency. For a passive
response the static integrand is nonnegative. Its finite joint limit therefore
implies integrability on the entire positive axis and identifies the integral.

## ii. Key results

* `passive_integral` converts the window limit to a finite Lebesgue integral.
* `static_value` identifies the real, nonnegative static response.

## iii. Table of contents

* A. Exhausting the positive axis
* B. Static sum rule

## iv. References

* ATLAS, `WantedExt.Physics.kramers_kronig`, task `af_e480caba60fc99952dcbf3d7`.
-/

open Complex Set MeasureTheory Filter
open scoped Real Topology Interval

namespace Electromagnetism.KramersKronig

variable {χ : ℂ → ℂ} {ω ε R : ℝ}

/-! ## A. Exhausting the positive axis -/

/-- Every positive frequency eventually lies inside the two independent cutoffs. -/
private lemma positive_cover :
    AECover (volume.restrict (Ioi (0 : ℝ))) cutoffs (fun p => Icc p.1 p.2) := by
  refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi ?_, fun _ => measurableSet_Icc⟩
  intro x hx
  filter_upwards [eventual_cutoffs (show 0 < x from hx) x] with p hp
  exact ⟨hp.1.2.le, hp.2.le⟩

/-- For a nonnegative trace, a finite window limit gives the ordinary positive integral. -/
public lemma passive_integral {f : ℝ → ℝ} {y : ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 < x → 0 ≤ f x)
    (hi : ∃ δ : ℝ, 0 < δ ∧ IntegrableOn (fun x => f x / x) (Ioo 0 δ))
    (ht : Tendsto (fun p : ℝ × ℝ => ∫ x in Icc p.1 p.2, f x / x) cutoffs (𝓝 y)) :
    IntegrableOn (fun x => f x / x) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), f x / x) = y := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let g := fun x => f x / x
  have hpos : ∀ᵐ x ∂μ, 0 ≤ g x := ae_restrict_of_forall_mem measurableSet_Ioi
    (fun x hx => div_nonneg (hn x hx) (le_of_lt hx))
  obtain ⟨δ, hδ, hlocal⟩ := hi
  have hfin : ∀ p : ℝ × ℝ, IntegrableOn g (Icc p.1 p.2) μ := by
    intro p
    have hrest : ContinuousOn g (Icc δ p.2) :=
      hf.continuousOn.div continuous_id.continuousOn (fun x hx => (hδ.trans_le hx.1).ne')
    unfold IntegrableOn μ
    rw [Measure.restrict_restrict measurableSet_Icc]
    apply (hlocal.union hrest.integrableOn_Icc).mono_set
    intro x hx
    rcases lt_or_ge x δ with h | h
    · exact Or.inl ⟨hx.2, h⟩
    · exact Or.inr ⟨h, hx.1.2⟩
  have ht' : Tendsto (fun p : ℝ × ℝ => ∫ x in Icc p.1 p.2, g x ∂μ) cutoffs (𝓝 y) := by
    refine ht.congr' ?_
    filter_upwards [eventual_cutoffs zero_lt_one 1] with p hp
    have hs : Icc p.1 p.2 ⊆ Ioi (0 : ℝ) := fun _ hx => hp.1.1.trans_le hx.1
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr hs]
  let _ : cutoffs.NeBot := by unfold cutoffs; infer_instance
  let _ : cutoffs.IsCountablyGenerated := by unfold cutoffs; infer_instance
  have hi' := positive_cover.integrable_of_integral_tendsto_of_nonneg_ae y hfin hpos ht'
  exact ⟨hi', positive_cover.integral_eq_of_tendsto y hi' ht'⟩

/-! ## B. Static sum rule -/

/-- The passive static susceptibility equals a nonnegative real spectral integral. -/
public lemma static_value
    (hc : ContinuousOn χ {z : ℂ | 0 ≤ z.im})
    (hx : ∀ z : ℂ, 0 ≤ z.im → χ (-star z) = star (χ z))
    (h : Tendsto (fullPV (fun x => (χ ↑x).im) 0) cutoffs (𝓝 (π * (χ 0).re)))
    (hn : ∀ x : ℝ, 0 < x → 0 ≤ (χ ↑x).im)
    (hi : ∃ δ : ℝ, 0 < δ ∧ IntegrableOn (fun x : ℝ => (χ ↑x).im / x) (Ioo 0 δ)) :
    χ 0 = ((2 / π * ∫ x in Ioi (0 : ℝ), (χ ↑x).im / x : ℝ) : ℂ) ∧
      0 ≤ 2 / π * ∫ x in Ioi (0 : ℝ), (χ ↑x).im / x := by
  have ho := fun x => (boundary_parity hx x).2
  have ht := zero_value ho h
  have hf : Continuous (fun x : ℝ => (χ ↑x).im) := continuous_im.comp (trace_continuous hc)
  have hval := (passive_integral hf hn hi ht).2
  have hz := ho 0
  simp only [neg_zero, ofReal_zero] at hz
  constructor
  · apply Complex.ext
    · rw [ofReal_re, hval]
      have hp := Real.pi_pos.ne'
      field_simp
    · rw [ofReal_im]
      linarith
  · apply mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le)
    exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      div_nonneg (hn x hx) (le_of_lt hx)

end Electromagnetism.KramersKronig
