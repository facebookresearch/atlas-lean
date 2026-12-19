/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Set.Piecewise

/-!
# Drying moisture trajectories

## i. Overview

A dry-basis moisture trajectory at fixed water activity. The model uses a constant-rate
stage only when the initial moisture exceeds the critical moisture. The falling-rate
stage is a single exponential in the excess moisture above equilibrium.

## ii. References

- *AENG 252*, Lecture 05, *Drying – Grain Drying, Types of Drying, Types of Dryers,
  Importance of Drying*, section “Drying rate periods”, for the critical and equilibrium
  moisture terminology. The two rate laws used here are stipulated empirical models.
  <http://eagri.org/eagri50/AENG252/lec14.html>
-/

public section

namespace Engineering.Process.Drying

/-- **Drying moisture trajectory.** At fixed equilibrium moisture `Xeq`, with critical
moisture `Xc`, initial moisture `X0`, constant rate parameter `c`, and falling-rate parameter
`kd`, use `X0 - c * t` through time `(X0 - Xc) / c` when `Xc < X0`. After that time use
`Xeq + (Xc - Xeq) * exp (-kd * (t - (X0 - Xc) / c))`. When `X0 ≤ Xc`, instead use
`Xeq + (X0 - Xeq) * exp (-kd * t)` at every time. The formulas are extended to all real
inputs using real division (in particular, division by zero is zero). -/
noncomputable def moistureTrajectory (Xeq Xc X0 c kd : ℝ) : ℝ → ℝ :=
  if Xc < X0 then
    let tc := (X0 - Xc) / c
    (Set.Iic tc).piecewise (fun t ↦ X0 - c * t)
      (fun t ↦ Xeq + (Xc - Xeq) * Real.exp (-kd * (t - tc)))
  else fun t ↦ Xeq + (X0 - Xeq) * Real.exp (-kd * t)

/-- **Trajectory with a switch.** If the initial moisture exceeds the critical moisture,
the trajectory is the linear branch on `t ≤ (X0 - Xc) / c` and the shifted exponential
branch on its complement, with real division. -/
lemma moistureTrajectory_of_critical_lt_initial {Xeq Xc X0 c kd : ℝ} (h : Xc < X0) :
    moistureTrajectory Xeq Xc X0 c kd =
      let tc := (X0 - Xc) / c
      (Set.Iic tc).piecewise (fun t ↦ X0 - c * t)
        (fun t ↦ Xeq + (Xc - Xeq) * Real.exp (-kd * (t - tc))) := by
  simp only [moistureTrajectory, ite_eq_left h]

/-- **Trajectory without a switch.** If the initial moisture is at or below the critical
moisture, the trajectory is the exponential from the initial moisture, at every time
and independently of the constant-rate parameter. -/
lemma moistureTrajectory_of_initial_le_critical {Xeq Xc X0 c kd : ℝ} (h : X0 ≤ Xc) :
    moistureTrajectory Xeq Xc X0 c kd =
      fun t ↦ Xeq + (X0 - Xeq) * Real.exp (-kd * t) := by
  simp only [moistureTrajectory, ite_eq_right (not_lt.mpr h)]

end Engineering.Process.Drying
