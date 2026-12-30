/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.PollDriverTrace

/-! # Traces of a polling driver with interleaved publications -/

namespace Cslib.Distributed.PollDriverTrace

open Cslib.Semantics.Peripheral.PollDriverSimulation (StepLabel visibleLabels)
open Cslib.Semantics.Peripheral.SampleReadyProtocol (deliveredIds)

variable {α : Type*}

-- Publication 2 overwrites 1 after the poll. Publication 3 arrives while 2 awaits emission.
private def interleaved (a b : α) : List (StepLabel α) :=
  [.visible (.poll false), .visible (.env (.publish 1 a)), .visible (.poll true),
    .visible (.env (.publish 2 b)), .visible (.read (some (2, b))), .internal,
    .visible (.env (.publish 3 a)), .visible (.deliver 2 b), .visible (.poll true),
    .visible (.read (some (3, a))), .visible (.deliver 3 a)]

example (a b : α) :
    (system α).MTr (.idle, 0, none) (interleaved a b) (.idle, 3, none) := by
  exact .stepL (Step.poll _ _) <|
    .stepL (Step.publish _ _ _ _) <|
    .stepL (Step.poll _ _) <|
    .stepL (Step.publish _ _ _ _) <|
    .stepL (Step.read _ _ _) <|
    .stepL (Step.internal _) <|
    .stepL (Step.publish _ _ _ _) <|
    .stepL (Step.emit _ _ _ _) <|
    .stepL (Step.poll _ _) <|
    .stepL (Step.read _ _ _) <|
    .stepL (Step.emit _ _ _ _) .refl

example (a b : α) : inputs ((interleaved a b).filterMap event?) =
    [.publish a, .publish b, .read, .publish a, .read] := rfl

example (a b : α) : deliveredIds (visibleLabels (interleaved a b)) = [2, 3] := rfl

-- The empty-read transition returns to idle without producing a sample.
example : (system Empty).Tr (.polled, 0, none) (.visible (.read none)) (.idle, 0, none) :=
  Step.readEmpty 0

-- A second emission cannot reuse a consumed sample.
example (v : α) : ¬ (system α).Tr (.idle, 1, none) (.visible (.deliver 1 v)) (.idle, 1, none) := by
  intro h
  cases h

end Cslib.Distributed.PollDriverTrace
