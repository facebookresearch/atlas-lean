/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.Hybrid.PCDSystem
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tests for rational PCD systems
-/

namespace ControlTheory.Hybrid

open Cslib.SemilinearInvariant Set

-- The same boundary point is included by one inequality and excluded by the other.
example : (fun _ ↦ (1 : ℝ)) ∈ PCDConstraint.region (d := 1) [⟨fun _ ↦ 1, 1, false⟩] ∧
    (fun _ ↦ (1 : ℝ)) ∉ PCDConstraint.region (d := 1) [⟨fun _ ↦ 1, 1, true⟩] := by
  simp [PCDConstraint.region, HalfSpace.carrier, dotProduct]

-- Even a system with no positive-time continuation at `x` admits the singleton visit.
example {d : ℕ} (S : PCDSystem d) (x : Fin d → ℚ) : S.RationalPointReachable x x := by
  let I : TimeInterval := ⟨0, ↑(0 : ℝ), True, le_rfl, fun _ ↦ WithTop.coe_ne_top⟩
  have hI : I.times = {0} := (I.times_eq_Icc (b := 0) trivial rfl).trans (Icc_self 0)
  refine ⟨I, fun _ i ↦ (x i : ℝ), ?_, rfl, 0, by simp [hI], rfl⟩
  rw [PCDSystem.IsTrajectory, hI]
  refine ⟨by simp [IsLeast, lowerBounds], continuousOn_const, ?_⟩
  simp [I]

private def unitSpeed : PCDSystem 1 where
  count := 1
  constraints _ := []
  velocity _ _ := 1
  nonempty _ := ⟨0, by simp [PCDConstraint.region]⟩
  partition _ := ⟨0, by simp [PCDConstraint.region], fun _ _ ↦ Subsingleton.elim _ _⟩

-- The unit-speed trajectory on the entire ray visits 1 at time 1.
example : unitSpeed.RationalPointReachable 0 1 := by
  let I : TimeInterval := ⟨0, ⊤, False, le_top, False.elim⟩
  have hI : I.times = Ici 0 := I.times_eq_Ici rfl
  refine ⟨I, fun t _ ↦ t, ⟨hI ▸ isLeast_Ici, (continuous_pi fun _ ↦ continuous_id).continuousOn,
    ?_⟩, by ext; simp, 1, by rw [hI]; exact zero_le_one, by ext; simp⟩
  intro t _ _
  apply hasDerivWithinAt_pi.mpr
  intro i
  simpa [PCDSystem.field, unitSpeed] using! hasDerivWithinAt_id t (Ici t)

end ControlTheory.Hybrid
