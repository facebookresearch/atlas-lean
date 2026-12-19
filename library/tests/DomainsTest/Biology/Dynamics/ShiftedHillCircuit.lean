/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ShiftedHillCircuit
import Mathlib.Tactic.NormNum

/-!
# Tests for the shifted Hill circuit model

The shifted Hill function is `1` at zero concentration and equals its fold change when that
fold change is `1`. A gene with no regulators has both extremal production rates equal to its
basal rate, and its field is basal production minus degradation. For one activating link with
fold change `3`, the extremal rates are `g` and `3 g`.
-/

open Domains.Biology.Dynamics.ShiftedHillCircuit

namespace DomainsTest.Biology.Dynamics.ShiftedHillCircuit

/-- At zero concentration a shifted Hill function with positive Hill coefficient equals `1`. -/
example (lam x0 : ℝ) : shiftedHill lam x0 1 0 = 1 := by
  simp [shiftedHill, MathlibExt.Biology.Dynamics.ToggleSwitch.hill]

/-- With fold change `1` the link has no effect at any concentration. -/
example (x0 x : ℝ) (n : ℕ) : shiftedHill 1 x0 n x = 1 := by
  simp [shiftedHill, MathlibExt.Biology.Dynamics.ToggleSwitch.hill]

/-- A gene with no regulators: both extremal production rates are its basal rate. -/
example (g : Unit → ℝ) (lam : Unit → Unit → ℝ) :
    minProduction (fun _ => ∅) g lam () = g () ∧
      maxProduction (fun _ => ∅) g lam () = g () := by
  simp [minProduction, maxProduction]

/-- A gene with no regulators: its field is basal production minus linear degradation. -/
example (g k : Unit → ℝ) (lam x0 : Unit → Unit → ℝ) (n : Unit → Unit → ℕ) (X : Unit → ℝ) :
    circuitField (fun _ => ∅) g k lam x0 n X () = g () - k () * X () := by
  simp [circuitField]

/-- One self-activating link with fold change `3`: the extremal rates are `g` and `3 g`. -/
example (g : Unit → ℝ) :
    minProduction (fun _ => {()}) g (fun _ _ => 3) () = g () ∧
      maxProduction (fun _ => {()}) g (fun _ _ => 3) () = g () * 3 := by
  norm_num [minProduction, maxProduction]

end DomainsTest.Biology.Dynamics.ShiftedHillCircuit
