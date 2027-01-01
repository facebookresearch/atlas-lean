/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.AvoidDescription

/-!
# Tests of descriptions of range avoidance instances

The description with one input `x`, the gate `¬x` and the outputs `x` and `¬x` describes an
instance, to which `00` is an answer and `01` is not. Descriptions with the operation code `5`,
with a gate that reads its own value, with an output wire out of range and with a wrong number of
outputs describe no instance.
-/

namespace CSLibExtTest.Computability.Circuit.AvoidDescription

open Cslib.Circuits Cslib.KortenHardTruthTableWanted Cslib.RangeAvoidanceWanted

-- One input `x`, the gate `¬x`, and the outputs `x` and `¬x`.
private def copyNegate : AvoidInstance Boolean.signature :=
  ⟨1, 2, ⟨.gate .empty ⟨.not, fun _ => .input 0⟩, fun j => [.input 0, .gate 0][j]⟩⟩

example : ofDescription (([true], [false, true]), [([false, true], [], [])], [[], [true]]) =
    some copyNegate := rfl

example : ValidAnswer Boolean.interpretation copyNegate [false, false] := by
  refine ⟨rfl, fun (u : Fin 1 → Bool) => ?_⟩
  change [u 0, !u 0] ≠ [false, false]
  cases u 0 <;> decide

example : ¬ ValidAnswer Boolean.interpretation copyNegate [false, true] :=
  fun h => h.2 (fun _ => false) rfl

-- Numerals may have zero bits at the high end. This circuit has one input and one output.
example : (ofDescription (([true, false], [true]), [], [[false]])).map (fun I => (I.n, I.m)) =
    some (1, 1) := rfl

-- Operation code `5`.
example : ofDescription (([], [true]), [([true, false, true], [], [])], [[]]) = none := rfl

-- The only gate negates its own value.
example : ofDescription (([], [true]), [([false, true], [], [])], [[]]) = none := rfl

-- The output is wire `1` of a circuit whose only wire is its input `0`.
example : ofDescription (([true], [true]), [], [[true]]) = none := rfl

-- Two outputs are announced and one is listed.
example : ofDescription (([true], [false, true]), [], [[]]) = none := rfl

end CSLibExtTest.Computability.Circuit.AvoidDescription
