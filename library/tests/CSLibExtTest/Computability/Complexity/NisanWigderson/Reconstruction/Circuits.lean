/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import CSLibExt.Computability.Complexity.NisanWigderson.Reconstruction.Circuits

open Cslib.Complexity.Classes Cslib.Complexity.NisanWigderson
open Cslib.Complexity.NisanWigderson.FlatCircuit

-- The negation and multiplexer gadgets on concrete inputs.
example : output negGates ![true] = false := by decide
example : output muxGates ![true, true, false] = true := by decide
example : output muxGates ![false, true, false] = false := by decide

-- XOR with a constant flips the output of a circuit when the constant is true.
example : output (xorConst true [ACGate.var (0 : Fin 2)]) ![true, false] = false := by decide
example : output (xorConst false [ACGate.var (0 : Fin 2)]) ![true, false] = true := by decide

-- The multiplexer on input 1 selects between reading input 0 and the constant true.
example : output (muxCircuit 1 [ACGate.var 0] [ACGate.const true]) ![false, true] = false := by
  decide
example : output (muxCircuit 1 [ACGate.var 0] [ACGate.const true]) ![false, false] = true := by
  decide

-- The specification of XOR with a constant, used as an API.
example {n : ℕ} (C : List (ACGate n)) (f : (Fin n → Bool) → Bool) (hC : Computes C f) :
    Computes (xorConst true C) fun a => !f a := by
  simpa using computes_xorConst true hC

-- Output bit `i` of the Nisan–Wigderson generator reads the seed at the positions listed by
-- `S i`; here `g` returns its only input bit, so the generator copies seed bits.
example :
    nwGen (ℓ := 1) (d := 2) (m := 2) ![![0], ![1]] (fun x => x 0) ![true, false] 0 = true := by
  decide
example :
    nwGen (ℓ := 1) (d := 2) (m := 2) ![![0], ![1]] (fun x => x 0) ![true, false] 1 = false := by
  decide
