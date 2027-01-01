/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.HockeyStickEvents

/-!
# Tests for events, data processing and composition of the hockey-stick divergence

* Composition with equal kernels and the second-stage factor `1` gives data processing, since the
  divergence of a law from itself at factor `1` is `0`.
* For the point masses at `0` and `1` on `ℕ`, the excess set at factor `2` is `{0}`, and the
  attainment equality on it gives the divergence `1`.
* The release of the input bit, `b ↦ pure b`, is `(0, 1)`-differentially private for `≠`.
-/

@[expose] public section

namespace Cslib.Crypto.PrivacyTests.HockeyStickEvents

open MeasureTheory Cslib.Crypto.Privacy MathlibExt.InformationTheory.HockeyStickDivergence
open scoped ENNReal NNReal

/-- Composition with `L = K` and `c₂ = 1`, `δ₂ = 0` recovers data processing at factor `c`. -/
example (p q : PMF ℕ) (K : ℕ → PMF Bool) (c : ℝ≥0) (hc : 1 ≤ c) :
    hockeyStick (p.bind K) (q.bind K) (c * 1) ≤ hockeyStick p q c + 0 :=
  (hockeyStick_events_dataProcessing_composition.{0, 0, 0} (X := ℕ) (Y := Bool)).2.2.2
    p q K K c 1 0 hc le_rfl fun x ↦ ((hockeyStick_eq_zero_iff _ _ _).mpr fun y ↦ by simp).le

/-- For point masses at `0` and `1`, the excess set at factor `2` is `{0}`, and the attainment
equality on it gives the divergence `1`. -/
example : hockeyStick (PMF.pure (0 : ℕ)) (PMF.pure 1) 2 = 1 := by
  have hA : {x : ℕ | ((2 : ℝ≥0) : ℝ≥0∞) * PMF.pure 1 x < PMF.pure 0 x} = {0} := by
    ext x
    rcases x with _ | _ | x <;> simp [PMF.pure_apply]
  have h := ((hockeyStick_events_dataProcessing_composition.{0, 0, 0} (X := ℕ) (Y := ℕ)).1
    (PMF.pure 0) (PMF.pure 1) 2 (by norm_num)).2.1
  rw [hA] at h
  rw [← h]
  simp [PMF.toMeasure_pure, measureReal_def]

/-- The release of the input bit is `(0, 1)`-differentially private for `≠`: the divergence of
two laws is at most `1`. -/
example : DifferentiallyPrivate (fun a b : Bool ↦ a ≠ b) (fun b ↦ (PMF.pure b).toMeasure) 0
    (ENNReal.ofReal 1) :=
  ((hockeyStick_events_dataProcessing_composition (X := Bool) (Y := Bool)).2.1
    (fun a b : Bool ↦ a ≠ b) PMF.pure 0 1 zero_le_one).mpr
    fun _ _ _ ↦ (hockeyStick_mem_Icc _ _ _).2

end Cslib.Crypto.PrivacyTests.HockeyStickEvents
