/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Elasticity.BoltTrial
import Mathlib.Tactic.NormNum

/-!
# Tests for a preloaded bolted joint

The joint admits a zero trial clamp but rejects a negative one.

## i. Overview

The numerical cases use stiffnesses two and three and preload six, with separation at ten.

## ii. Key results

At the threshold the trial is still admissible and the bolt carries the applied load alone.

## iii. Table of contents

* A. Forces below, at and above the threshold

## iv. References

* `PhyslibExt.Elasticity.BoltTrial`

## A. Forces below, at and above the threshold
-/

open BoltTrial Elasticity.ContactAndLubrication Statistics.DesignSensitivity

/-- Below separation the two force increments share the load. -/
example : trial 2 3 5 = 1 ∧ closed 2 3 6 5 ∧ member 2 3 6 5 = 3 ∧ bolt 2 3 6 5 = 8 := by
  norm_num [trial, tipDisplacement, closed, Q, contactForce, member, bolt, max_def]

/-- The onset of separation admits the trial even though compression has run out. -/
example (b m F : ℝ) (hb : 0 < b) (hm : 0 < m) (hf : 0 < F) :
    let P := F * (b + m) / m
    closed b m F P ∧ Q b m F P = 0 ∧ member b m F P = 0 ∧ bolt b m F P = P := by
  intro P
  have hp : 0 ≤ P := div_nonneg (mul_nonneg hf.le (add_pos hb hm).le) hm.le
  obtain ⟨_, _, _, hclosed, hzero, _, _, tension, _⟩ := rules b m F P hb hm hf hp
  have hq := hzero.mpr rfl
  have clamp : member b m F P = 0 := by simp [member, hq]
  exact ⟨hclosed.mpr le_rfl, hq, clamp, by rw [tension, clamp, add_zero]⟩

/-- Above separation only the trial force is negative. -/
example : Q 2 3 6 15 = -3 ∧ ¬ closed 2 3 6 15 ∧ member 2 3 6 15 = 0 ∧ bolt 2 3 6 15 = 15 := by
  norm_num [trial, tipDisplacement, closed, Q, contactForce, member, bolt, max_def]
