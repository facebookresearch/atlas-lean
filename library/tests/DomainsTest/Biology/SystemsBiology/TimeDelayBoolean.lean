/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.TimeDelayBoolean

/-! # The independent flip kernel and constrained EM -/

open Domains.Biology.SystemsBiology.TimeDelayBoolean

example (a : Parameters) (i : Cell) : joint a i i = a.2 i * (1 - a.1) ^ 3 := by
  simp [joint_eq]

example (a : Parameters) :
    joint a (fun _ => false) (fun _ => true) = a.2 (fun _ => false) * a.1 ^ 3 := by
  simp [joint, BooleanCube.bitFlipMass]

-- There is a maximizing score, but a zero-cell constrained EM run can stay away from it.
example :
    let y := fun _ : Fin 1 => (fun _ : Fin 3 => false)
    let f : Cell := ![false, false, true]
    (pScores y f).Nonempty ∧ ∃ a, emStep y f a a ∧ a.1 ∉ pScores y f := by
  intro y f
  exact ⟨pScores_nonempty y f, _, suboptimal_fixed_point.1, suboptimal_fixed_point.2⟩
