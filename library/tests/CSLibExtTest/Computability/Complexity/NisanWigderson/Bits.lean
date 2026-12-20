/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import CSLibExt.Computability.Complexity.NisanWigderson.Bits

open Cslib.Complexity.NisanWigderson Cslib.NisanWigdersonDesign

-- Low bits are listed least significant first, and `bitsToNat` reads them back.
example : natBits 3 6 = [false, true, true] := by decide
example : bitsToNat [false, true, true] = 6 := by decide
example : bitsToNat (natBits 4 11) = 11 := by decide

-- Entry `i` of a truth table is the value at the low bits of `i`.
example : truthTable (fun l => l.headD false) 2 = [false, true, false, true] := by decide
example : truthTable (fun l => l.all id) 2 = [false, false, false, true] := by decide

-- `ofTable` reads entry `a₀ + 2 a₁`, and an index past the end reads as false.
example : ofTable 2 [false, true, true, false] ![true, false] = true := by decide
example : ofTable 2 [false, true] ![true, true] = false := by decide

-- A truth table reads back to its function.
example (f : List Bool → Bool) (a : Fin 3 → Bool) :
    ofTable 3 (truthTable f 3) a = f (List.ofFn a) :=
  ofTable_truthTable f a

example : (truthTable (fun l => l.headD false) 5).length = 32 := by simp [truthTable]

-- The block of the mask `5 = 0b101` has two elements.
example : (blockFromMask 4 5).card = 2 := by rw [card_blockFromMask]; decide
