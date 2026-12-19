/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.LaplaceTransform.Periodic
import Mathlib.Topology.Algebra.Order.Floor
import MathlibExt.Analysis.LaplaceTransform.BasicProperties

/-!
# Tests for Laplace transforms of periodic functions

The hypotheses of `laplace_of_periodic` and `laplace_of_periodic_of_re_pos` hold for every
continuous function and for the discontinuous sawtooth `Int.fract`, and for the constant function
`1` the formula agrees with the transform `1 / s` from `hasLaplace_one`.
-/

open Filter MeasureTheory Set
open scoped Topology
open WantedExt.Analysis.ScalarModelReferenceAdaptiveTrackingWanted (PiecewiseContinuousOnNonneg)

/-- A continuous function is piecewise continuous on `[0, ∞)`. -/
private theorem piecewiseContinuousOnNonneg_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    PiecewiseContinuousOnNonneg f :=
  ⟨fun _ _ => ⟨∅, finite_empty, hf.continuousOn⟩,
    fun t _ => ⟨f t, hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩,
    fun t _ => ⟨f t, hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩

/-- The sawtooth `Int.fract`, which jumps from `1` back to `0` at every integer, is piecewise
continuous on `[0, ∞)`. -/
private theorem piecewiseContinuousOnNonneg_fract :
    PiecewiseContinuousOnNonneg (Int.fract : ℝ → ℝ) := by
  refine ⟨fun T _ => ⟨(fun n : ℤ => (n : ℝ)) '' Icc 0 ⌈T⌉, (finite_Icc _ _).image _,
    fun x hx => (continuousAt_fract fun h => hx.2 ⟨⌊x⌋, ⟨Int.floor_nonneg.2 hx.1.1,
      (Int.floor_le_floor hx.1.2).trans (Int.floor_le_ceil T)⟩, h.symm⟩).continuousWithinAt⟩,
    fun t _ => ?_, fun t _ => ?_⟩
  · by_cases h : t = ⌊t⌋
    · exact ⟨1, by rw [h]; exact tendsto_fract_left' _⟩
    · exact ⟨Int.fract t, (continuousAt_fract h).tendsto.mono_left nhdsWithin_le_nhds⟩
  · by_cases h : t = ⌊t⌋
    · exact ⟨0, by
        rw [h]; exact (tendsto_fract_right' _).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)⟩
    · exact ⟨Int.fract t, (continuousAt_fract h).tendsto.mono_left nhdsWithin_le_nhds⟩

/-- The sawtooth `Int.fract` has period `1`, so its Laplace transform is determined by `[0, 1]`. -/
example {s : ℝ} (hs : 0 < s) :
    LaplaceConvergent (fun t => ((Int.fract t : ℝ) : ℂ)) s ∧
      laplace (fun t => ((Int.fract t : ℝ) : ℂ)) s =
        (∫ t in (0 : ℝ)..1, Complex.exp (-s * t) * (Int.fract t : ℝ)) /
          (1 - Complex.exp (-s * (1 : ℝ))) :=
  laplace_of_periodic piecewiseContinuousOnNonneg_fract one_pos
    (fun t _ => Int.fract_add_one t) hs

/-- The same for the sawtooth at a complex parameter in the right half-plane. -/
example {s : ℂ} (hs : 0 < s.re) :
    laplace (fun t => ((Int.fract t : ℝ) : ℂ)) s =
      (∫ t in (0 : ℝ)..1, Complex.exp (-s * t) * (Int.fract t : ℝ)) /
        (1 - Complex.exp (-s * (1 : ℝ))) :=
  (laplace_of_periodic_of_re_pos piecewiseContinuousOnNonneg_fract one_pos
    (fun t _ => Int.fract_add_one t) hs).2

/-- The cosine has period `2π`. -/
example {s : ℝ} (hs : 0 < s) :
    laplace (fun t => (Real.cos t : ℂ)) s =
      (∫ t in (0 : ℝ)..2 * Real.pi, Complex.exp (-s * t) * Real.cos t) /
        (1 - Complex.exp (-s * (2 * Real.pi : ℝ))) :=
  (laplace_of_periodic (piecewiseContinuousOnNonneg_of_continuous Real.continuous_cos)
    Real.two_pi_pos (fun t _ => Real.cos_add_two_pi t) hs).2

/-- For the constant function `1`, with any period `P > 0`, the formula gives the transform
`1 / s` of `hasLaplace_one`. -/
example {P : ℝ} (hP : 0 < P) {s : ℝ} (hs : 0 < s) :
    (∫ t in (0 : ℝ)..P, Complex.exp (-s * t)) / (1 - Complex.exp (-s * P)) = (s : ℂ)⁻¹ := by
  have h := (laplace_of_periodic (f := fun _ => (1 : ℝ))
    (piecewiseContinuousOnNonneg_of_continuous continuous_const) hP (fun _ _ => rfl) hs).2
  simp only [Complex.ofReal_one, mul_one] at h
  exact h.symm.trans (hasLaplace_one (s := (s : ℂ)) (by simpa using hs)).2
