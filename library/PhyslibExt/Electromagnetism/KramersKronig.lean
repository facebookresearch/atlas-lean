/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import PhyslibExt.Electromagnetism.KramersKronigStatic
import Mathlib.Tactic.Ring

/-!
# The Kramers–Kronig dispersion relations

This module assembles the full-line and half-line relations and the passive static sum rule.

## i. Overview

Pulling the Cauchy integral back to a logarithmic rectangle gives independent
control of the two semicircles. The small arc only needs continuity on the
closed upper half-plane. The original local Hölder assumption is retained as
`_h_holder`, since the proof does not require a quantitative modulus.

Crossing symmetry folds both boundary integrals onto positive frequencies.
The static sum rule follows by exhausting the positive axis with the same
windows and using passivity to obtain integrability.

## ii. Key results

* `kramers_kronig` combines the two full-line limits, their positive-frequency
  forms and the passive static sum rule.

## iii. Table of contents

* A. Dispersion relations

## iv. References

* ATLAS, `WantedExt.Physics.kramers_kronig`, task `af_e480caba60fc99952dcbf3d7`.
* The original source qualifications and equation locators are reproduced below.
-/

open MeasureTheory Filter Topology Electromagnetism.KramersKronig

namespace WantedExt.Physics

/-! ## A. Dispersion relations -/

/-- **Kramers–Kronig dispersion relations.** Let `χ : ℂ → ℂ` be holomorphic on the open
upper half-plane, continuous on its closure, and satisfy crossing symmetry
`χ (-conj ω) = conj (χ ω)` on the closed upper half-plane, power-law decay
`‖χ ω‖ ≤ C * (1 + ‖ω‖) ^ (-α)` there for some `C > 0` and `α > 0`, and local Hölder
continuity of its real-line restriction near every real point, with an exponent
`β ∈ (0, 1]` that may depend on the point.

Then at every real frequency `ω`, the real and imaginary parts of `χ` form a
Hilbert-transform pair: the full-line Cauchy principal-value integrals converge with
`Re χ(ω) = (1/π) P.V. ∫ Im χ(ω')/(ω'-ω) dω'` and
`Im χ(ω) = -(1/π) P.V. ∫ Re χ(ω')/(ω'-ω) dω'`, and the half-line form
`Re χ(ω) = (2/π) P.V. ∫₀^∞ ω' Im χ(ω')/(ω'²-ω²) dω'` holds. For `ω ≠ 0` the half-line
form `Im χ(ω) = -(2ω/π) P.V. ∫₀^∞ Re χ(ω')/(ω'²-ω²) dω'` also holds. Each principal
value is the joint limit as the excluded radius `ε → 0⁺` and the truncation `R → ∞`;
the half-line integrals exclude `(|ω|-ε, |ω|+ε)` from `[0, R]`, which at `ω = 0` is the
improper integral over `[ε, R]`.

In particular, in a passive medium (`Im χ(ω') ≥ 0` for `ω' > 0`), if `Im χ(ω')/ω'` is
integrable near `0`, then `χ(0) = (2/π) ∫₀^∞ Im χ(ω')/ω' dω' ≥ 0` as a real number.

Sources: University of Rochester, PHY 415 (Fall 2023), "Unit 5-6: The Kramers-Kronig Relation",
Eq. (5.6.6) (the principal value, by symmetric ε-excision) and Eqs. (5.6.8)–(5.6.9) (the two
full-line relations); MIT OpenCourseWare, 8.512 Theory of Solids II (Spring 2009), Lecture 3, §3.2,
Eqs. (3.10)–(3.11) (the two full-line relations as a principal-value pair with factor 1/π; their
signs are not credited to these notes); University of Washington, Chemistry 553 (Spring 2011),
Lecture 20, "Kramer-Kronig Relations", Eq. (20.7) (the two half-line forms). These notes do not
state the joint ε → 0⁺, R → ∞ limit, the continuity, power-law and Hölder hypotheses, or the static
sum rule. -/
public theorem kramers_kronig {χ : ℂ → ℂ}
    (h_holo : DifferentiableOn ℂ χ {ω : ℂ | 0 < ω.im})
    (h_cont : ContinuousOn χ {ω : ℂ | 0 ≤ ω.im})
    (h_cross : ∀ ω : ℂ, 0 ≤ ω.im → χ (-star ω) = star (χ ω))
    (h_decay : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ ω : ℂ, 0 ≤ ω.im → ‖χ ω‖ ≤ C * (1 + ‖ω‖) ^ (-α))
    (_h_holder : ∀ ω₀ : ℝ, ∃ β L : NNReal, ∃ δ : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < δ ∧
      HolderOnWith L β (fun x : ℝ => χ (x : ℂ)) (Set.Ioo (ω₀ - δ) (ω₀ + δ))) :
    (∀ ω : ℝ,
      Filter.Tendsto
        (fun p : ℝ × ℝ =>
          (∫ x in (-p.2)..(ω - p.1), (χ (x : ℂ)).im / (x - ω)) +
          (∫ x in (ω + p.1)..p.2, (χ (x : ℂ)).im / (x - ω)))
        (𝓝[>] 0 ×ˢ Filter.atTop) (𝓝 (Real.pi * (χ (ω : ℂ)).re)) ∧
      Filter.Tendsto
        (fun p : ℝ × ℝ =>
          ∫ x in (Set.Icc 0 p.2 \ Set.Ioo (|ω| - p.1) (|ω| + p.1)),
            (x * (χ (x : ℂ)).im / (x ^ 2 - ω ^ 2)))
        (𝓝[>] 0 ×ˢ Filter.atTop) (𝓝 (Real.pi / 2 * (χ (ω : ℂ)).re)) ∧
      Filter.Tendsto
        (fun p : ℝ × ℝ =>
          (∫ x in (-p.2)..(ω - p.1), (χ (x : ℂ)).re / (x - ω)) +
          (∫ x in (ω + p.1)..p.2, (χ (x : ℂ)).re / (x - ω)))
        (𝓝[>] 0 ×ˢ Filter.atTop) (𝓝 (-Real.pi * (χ (ω : ℂ)).im))) ∧
    (∀ ω : ℝ, ω ≠ 0 →
      Filter.Tendsto
        (fun p : ℝ × ℝ =>
          ∫ x in (Set.Icc 0 p.2 \ Set.Ioo (|ω| - p.1) (|ω| + p.1)),
            ((χ (x : ℂ)).re / (x ^ 2 - ω ^ 2)))
        (𝓝[>] 0 ×ˢ Filter.atTop) (𝓝 (-Real.pi * (χ (ω : ℂ)).im / (2 * ω)))) ∧
    (((∀ ω' : ℝ, 0 < ω' → 0 ≤ (χ (ω' : ℂ)).im) ∧
      (∃ δ : ℝ, 0 < δ ∧
        IntegrableOn (fun x : ℝ => (χ (x : ℂ)).im / x) (Set.Ioo 0 δ))) →
      (χ 0 = ((2 / Real.pi * ∫ x in Set.Ioi (0 : ℝ), (χ (x : ℂ)).im / x : ℝ) : ℂ)) ∧
      (0 ≤ 2 / Real.pi * ∫ x in Set.Ioi (0 : ℝ), (χ (x : ℂ)).im / x)) := by
  have hp := full_line h_holo h_cont h_decay
  have hodd := fun x => (boundary_parity h_cross x).2
  have heven := fun x => (boundary_parity h_cross x).1
  have hc := trace_continuous h_cont
  have hi : Continuous (fun x : ℝ => (χ ↑x).im) := Complex.continuous_im.comp hc
  have hr : Continuous (fun x : ℝ => (χ ↑x).re) := Complex.continuous_re.comp hc
  refine ⟨?_, ?_, ?_⟩
  · intro ω
    refine ⟨(hp ω).1, ?_, (hp ω).2⟩
    have h := half_odd hi hodd ω (hp |ω|).1
    have heq : (χ ↑|ω|).re = (χ ↑ω).re := by
      rcases le_or_gt 0 ω with hω | hω
      · rw [abs_of_nonneg hω]
      · rw [abs_of_neg hω, heven]
    rw [heq, show Real.pi * (χ ↑ω).re / 2 = Real.pi / 2 * (χ ↑ω).re by ring] at h
    exact h
  · intro ω hω
    have h := half_even hr heven hω (hp |ω|).2
    have heq : -Real.pi * (χ ↑|ω|).im / (2 * |ω|) =
        -Real.pi * (χ ↑ω).im / (2 * ω) := by
      rcases le_or_gt 0 ω with hw | hw
      · rw [abs_of_nonneg hw]
      · rw [abs_of_neg hw, hodd, mul_neg, mul_neg, neg_div_neg_eq]
    rw [heq] at h
    exact h
  · rintro ⟨hn, hlocal⟩
    have h₀ := (hp 0).1
    rw [Complex.ofReal_zero] at h₀
    exact static_value h_cont h_cross h₀ hn hlocal

end WantedExt.Physics
