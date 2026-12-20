/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.Turing.SingleTape.RightInfinite

/-! # Boundary moves and acceptance on a right-infinite tape -/

open Cslib.Turing Cslib.Turing.RightInfiniteTM Cslib.Turing.SingleTapeTM.FoldedTape
open Relation

namespace CSLibExtTest.RightInfiniteTM

-- Move right, remembering the scanned bit and complementing it on the tape.
private def scan (final : Set Bool) : RightInfiniteTM Bool Bool where
  start := false
  blank := false
  accept := final
  δ _ a := (a, !a, .right)
  onTape := by
    intro w c _
    simp [step, HalfCfg.step]

-- The empty word can be accepted at time zero.
example : [] ∈ (scan {false}).accepts := ⟨_, ReflTransGen.refl, rfl⟩

-- The first step reads the input at zero, not the following blank.
example : [true] ∈ (scan {true}).accepts :=
  ⟨⟨true, 1, Function.update (initial false false [true]).tape 0 false⟩,
    ReflTransGen.single rfl, rfl⟩

-- A left move from one writes at one and leaves the other cells alone.
example :
    let c : HalfCfg Bool Bool := ⟨true, 1, (initial true false [true]).tape⟩
    (step (fun _ a ↦ (a, true, .left)) c).map (fun d ↦ (d.state, d.pos, d.tape 0,
      d.tape 1, d.tape 2)) = some (false, 0, true, true, false) := rfl

-- Even if the start state accepts, a left instruction on the empty input is forbidden.
example (M : RightInfiniteTM Bool Bool) (q a : Bool) : M.δ M.start M.blank ≠ (q, a, .left) := by
  intro h
  have hs := M.onTape [] _ ReflTransGen.refl
  simp [step, HalfCfg.step, initial, h] at hs

end CSLibExtTest.RightInfiniteTM
