/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.AffineEvaluatorObstruction
import Mathlib.Data.Fin.VecNotation
meta import CSLibExt.Computability.Circuit.AffineEvaluatorObstruction
meta import Mathlib.Data.Fin.VecNotation

/-! # Sharp error counts and data-independent slice offsets -/

open Cslib.Circuits Cslib.Circuits.XorEvaluator
local notation "XB" => Signature.mk (Option Bool) (fun o => Option.elim o 2 (fun _ => 0))

-- One program bit and two data pins. The program controls the parity bias via a constant-one
-- gate and two XOR gates; data pin 1 (the last pin) does not feed the proposed evaluator.
private def sample : Circuit XB 3 1 :=
  let p : Program XB 3 1 := .gate .empty ⟨some true, Fin.elim0⟩
  let q := p.gate ⟨none, ![.input 0, .gate 0]⟩
  ⟨q.gate ⟨none, ![.gate 1, .input 1]⟩, fun _ => .gate 2⟩

private def failures (p : Bool) :=
  [(false, false), (false, true), (true, false), (true, true)].countP fun (a, b) =>
    sample.eval xorWithConstants ![p, a, b] 0 != !(a && b)

#guard failures false == 1
#guard failures true == 3
#guard [false, true].all fun a => [false, true].all fun b =>
  sample.eval xorWithConstants ![false, a, b] 0 == !(sample.eval xorWithConstants ![true, a, b] 0)

-- No program pins at all; the uniform-data bound still applies.
example (c : Circuit XB (0 + (2 + 2)) 1) :
    4 ≤ (Finset.univ.filter fun x : Fin (2 + 2) → Bool =>
      c.eval xorWithConstants (Fin.append Fin.elim0 x) 0 ≠ !(x 0 && x 1)).card := by
  simpa using nand_slice_error_count c 0 Fin.elim0

#print axioms program_slices
#print axioms nand_face_errors
#print axioms nand_slice_error_count
#print axioms bounded_nand_obstruction
#print axioms all_pins_nand_obstruction
