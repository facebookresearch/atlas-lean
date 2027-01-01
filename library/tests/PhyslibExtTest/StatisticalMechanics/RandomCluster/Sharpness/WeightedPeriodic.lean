/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedPeriodic

/-!
# Tests for `PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.WeightedPeriodic`

* `phaseSup_critical_eq`: for the two-phase profile `max (β - 3) 0`, the supremum over phases
  has critical point `3`;
* `phaseSup_pos_iff` on an explicit two-phase family;
* `le_phaseEnvelope`: each phase is below the envelope.
-/

@[expose] public section

namespace PhyslibExtTest.StatisticalMechanics.RandomCluster.Sharpness.WeightedPeriodic

open _root_.StatMech.OSSS.FKSharpnessWeightedPeriodic

/-- A two-phase percolation profile with threshold `3`: `θ a β = max (β - 3) 0`. -/
noncomputable def theta3 (_ : Bool) (beta : ℝ) : ℝ := max (beta - 3) 0

/-- `theta3` is positive exactly above `3`. -/
theorem theta3_pos_iff (a : Bool) (beta : ℝ) : 0 < theta3 a beta ↔ 3 < beta := by
  simp [theta3, lt_max_iff, sub_pos]

-- The supremum over phases of `theta3` has critical point `3`.
example : sSup {beta | Finset.univ.sup' Finset.univ_nonempty (fun a => theta3 a beta) = 0} = 3 :=
  phaseSup_critical_eq theta3 3 (fun _ _ => le_max_right _ _) theta3_pos_iff

-- `phaseSup_pos_iff`: the supremum over phases is positive iff some phase is.
example : 0 < Finset.univ.sup' Finset.univ_nonempty (fun a : Bool => if a then (1 : ℝ) else 0) :=
  (phaseSup_pos_iff _).2 ⟨true, by norm_num⟩

-- Each phase is below the envelope.
example (theta : Bool → ℕ → ℝ) (n : ℕ) : theta true n ≤ phaseEnvelope theta n :=
  le_phaseEnvelope theta true n

end PhyslibExtTest.StatisticalMechanics.RandomCluster.Sharpness.WeightedPeriodic
