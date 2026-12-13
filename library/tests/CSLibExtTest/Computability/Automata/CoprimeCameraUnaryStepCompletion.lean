/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.CoprimeCameraUnaryStepCompletion
public meta import CSLibExt.Computability.Automata.CoprimeCameraUnaryStepCompletion

open StepLens
-- From inr true the square reports inl true, the last intermediate; the cube is constant inl false.
example : fits (fun x : Bool ⊕ Bool => match x with | .inl _ => false | .inr j => j)
    (fun _ => false) (fun x => match x with
      | .inl _ => .inl false
      | .inr false => .inl true
      | .inr true => .inr false) := by
  intro x; rcases x with b|b <;> cases b <;> decide
