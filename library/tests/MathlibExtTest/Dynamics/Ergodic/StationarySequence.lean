/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.Ergodic.StationarySequence
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Tests for stationary sequences and path shifts
-/

open MeasureTheory
open MathlibExt.Dynamics.Ergodic.BernoulliShift
open MathlibExt.Dynamics.Ergodic.StationarySequence

namespace MathlibExtTest.Dynamics.Ergodic.StationarySequence

-- The one-sided path (0, 1, 2, …) changes at coordinate zero under the shift.
example : ¬ IsStationary (diracProba (0 : ℝ)) (fun (i : ℕ) _ => (i : ℝ))
    (fun _ => measurable_const) := by
  rw [isStationary_iff]
  intro h
  have he := h.map_eq
  rw [Measure.map_const, measure_univ, one_smul, Measure.map_dirac' h.measurable,
    dirac_eq_dirac_iff] at he
  have h0 := congrFun he 0
  simp [SymbolicDynamics.FullShift.shift_apply] at h0

-- A point mass on the constant two-sided path is stationary ergodic.
example : IsStationaryErgodic (diracProba (0 : ℝ)) (fun (_ : ℤ) _ => (7 : ℝ))
    (fun _ => measurable_const) := by
  rw [isStationaryErgodic_iff, Measure.map_const, measure_univ, one_smul]
  refine Ergodic.of_preimage_eq ⟨measurable_twoSidedShift, ?_⟩ ?_
  · exact Measure.map_dirac' measurable_twoSidedShift _
  · intro A hA _
    rw [Filter.eventuallyEmptyOrUniv_iff']
    by_cases h : (fun _ : ℤ => (7 : ℝ)) ∈ A
    · right
      simp [ae_dirac_eq, h]
    · left
      rw [ae_eq_empty, Measure.dirac_apply' _ hA, Set.indicator_of_notMem h]

example : shift^[3] (fun i : ℕ => (i : ℝ)) 0 = (3 : ℕ) := by
  obtain ⟨_, _, _, _, h⟩ := oneSided_representation (diracProba (0 : ℝ))
    (fun (i : ℕ) _ => (i : ℝ)) (fun _ => measurable_const)
  exact h _ 3

-- Negative time is evaluated using the inverse of the shift.
example : ((twoSidedShiftEquiv.toEquiv : Equiv.Perm (ℤ → ℝ)) ^ (-3 : ℤ))
    (fun i => (i : ℝ)) 0 = ((-3 : ℤ) : ℝ) := by
  obtain ⟨_, _, _, _, _, _, h⟩ := twoSided_representation (diracProba (0 : ℝ))
    (fun (i : ℤ) _ => (i : ℝ)) (fun _ => measurable_const)
  exact h _ (-3)

end MathlibExtTest.Dynamics.Ergodic.StationarySequence
