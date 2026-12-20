/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.Arithmetic.WeightedThresholdNand
import Mathlib.Data.Fin.VecNotation
meta import CSLibExt.Computability.Circuit.Arithmetic.WeightedThresholdNand
meta import Mathlib.Data.Fin.VecNotation

/-! # Signed threshold tests: execute four Boolean assignments in parallel -/

open Cslib.Circuits Cslib.Circuits.WeightedThreshold

-- Bit positions 0,1,2,3 represent 00,01,10,11. Each NAND updates all four rows at once.
-- An invalid gate reference in this independent wiring check is an indexing error.
private def answers (a b bias : ℤ) : BitVec 4 :=
  let c := threshold (n := 2) (by decide) ![a, b] bias
  let input : Fin 2 → BitVec 4 := ![12#4, 10#4]
  let table := c.program.foldl (init := (#[] : Array (BitVec 4))) fun values line =>
    let arg := fun (k : Fin 2) => Wire.elim input (fun i => values[i.val]!) (line.wires k)
    values.push (~~~(arg 0 &&& arg 1))
  Wire.elim input (fun i => table[i.val]!) (c.outputs 0)

-- Opposite endpoint weights cancel exactly, both at zero input and when both bits are set.
#guard answers 4 (-4) 0 == 4#4
#guard answers 4 (-4) (-4) == 13#4
-- All coefficients at the negative or positive endpoint; equality must not be accepted.
#guard answers (-4) (-4) (-4) == 1#4
#guard answers 4 4 4 == 8#4
#guard answers 0 0 (-1) == 15#4
#guard answers 0 0 0 == 0#4
#guard (threshold (n := 2) (by decide) ![4, -4] 0).size ≤ 244

#print axioms threshold
#print axioms threshold_spec
