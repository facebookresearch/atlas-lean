/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.IkenBound
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-!
# Tests for Iken's bound

A descending line checks the sign and period normalisation of the drag integral alone.
For periodic profiles, uniform pressure equal to the water pressure gives the endpoint `N = 0`.
-/

open MeasureTheory WantedExt.EarthScience.CryosphereMathematicalGlaciologyWanted

example : meanBasalDrag 2 (fun _ => 3) (fun x => -x) = -3 := by
  simp_rw [meanBasalDrag, deriv_neg'', intervalIntegral.integral_const, smul_eq_mul]
  norm_num

example (b s : ℝ → ℝ) (hb : ∃ K, LipschitzWith K b) (hs : ∃ K, LipschitzWith K s)
    (hbper : Function.Periodic b 2) (hsper : Function.Periodic s 2)
    (hsb : ∀ x, b x ≤ s x) (hpos : 0 < essSup (deriv b) volume) :
    meanBasalDrag 2 (fun _ => 3) s ≤ 0 := by
  have hp : overburdenPressure 2 (fun _ => 3) = 3 := by
    norm_num [overburdenPressure, intervalIntegral.integral_const, smul_eq_mul]
  simpa [hp] using
    iken_bound_subglacial_basal_cavitation 2 3 _ b s (fun _ => 3) (by norm_num) hb hs
      hbper hsper hsb rfl hpos intervalIntegrable_const (fun _ => by norm_num)
      (fun _ _ => rfl) (fun _ _ => le_rfl) (by simp [hp])
