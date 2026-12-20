/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.BoundedNandEvaluator
import Mathlib.Data.Fin.VecNotation
meta import CSLibExt.Computability.Circuit.BoundedNandEvaluator
meta import Mathlib.Data.Fin.VecNotation

/-! # Running the same evaluator on different binary descriptions -/

open Cslib.Circuits Cslib.Circuits.BoundedNand
local notation "Basis" => Signature.mk Unit (fun _ => 2)
private abbrev nandOp := fun (_ : Unit) (v : Fin 2 → Bool) => !(v 0 && v 1)

-- Cache gate values in program order so execution costs do not depend on repeated fan-out.
private def cache {n g} (p : Program Basis n g) (x : Fin n → Bool) : Vector Bool g :=
  match p with
  | .empty => #v[]
  | .gate q l => let v := cache q x; v.push (l.eval nandOp x v.get)

private theorem cache_eq {n g} (p : Program Basis n g) (x : Fin n → Bool) :
    (cache p x).get = p.eval nandOp x := by
  induction p with
  | empty => exact Subsingleton.elim _ _
  | @gate j p l ih =>
    funext i; refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Program.eval_gate_last]
      change ((cache p x).push _)[j] = _
      rw [Vector.getElem_push_eq, ih]
    · rw [Program.eval_gate_castSucc]
      change ((cache p x).push _)[k.val] = _
      rw [Vector.getElem_push_lt k.isLt]; exact congrFun ih k

private def runPins {n m} (c : Circuit Basis n m) (x : Fin n → Bool) (i : Fin m) :=
  Wire.elim x (cache c.program x).get (c.outputs i)
example {n m} (c : Circuit Basis n m) (x : Fin n → Bool) : runPins c x = c.eval nandOp x := by
  funext i; simp only [runPins, cache_eq]; rfl

private def exampleCircuit : Circuit Basis 2 2 :=
  ⟨.gate .empty ⟨(), ![.input 0, .input 1]⟩, ![.gate 0, .input 1]⟩

-- The four two-bit fields are 0, 1, 2, 1. Check the encoder against hand-supplied pins.
#guard List.ofFn (describe exampleCircuit) == [false, false, true, false, false, true, true, false]
private abbrev run (code : Fin 8 → Bool) (x : Fin 2 → Bool) :=
  List.ofFn (runPins (interpreter 2 1 2) (Fin.append x code))
#guard (interpreter 2 1 2).size == 49
#guard (interpreter 1 0 0).size == 0
#guard run (describe exampleCircuit) ![false, true] == [true, true]
#guard run (describe exampleCircuit) ![true, true] == [false, true]
-- Same shape, different program: negate input 1 and duplicate the result.
#guard run ![true,false,true,false,false,true,false,true] ![false, true] == [false, false]
-- Bad operand 3 and bad output 3 both select input pin 0, not a false literal.
#guard run ![true,true,false,false,false,true,true,true] ![true, false] == [false, true]

-- A second instruction actually reads the first result, not a fresh input.
private def twoSteps : Circuit Basis 1 1 :=
  let p : Program Basis 1 1 := .gate .empty ⟨(), fun _ => .input 0⟩
  ⟨p.gate ⟨(), fun _ => .gate 0⟩, fun _ => .gate 1⟩
#guard [false, true].all fun x =>
  runPins (interpreter 1 2 1) (Fin.append ![x] (describe twoSteps)) 0 == x
-- No simulated gates: the output selector can still pick either input pin.
#guard runPins (interpreter 2 0 1) ![false,true,true,false] 0

#print axioms interpreter_describe
#print axioms interpreter_size
#print axioms interpreter_size_quadratic
