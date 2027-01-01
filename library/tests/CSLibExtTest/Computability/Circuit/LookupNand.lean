/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.LookupNand
import Mathlib.Data.Fin.VecNotation

/-!
# NAND lookup tests

The middle two addresses select different indices under big-endian and little-endian lookup.
Their outputs differ between conventions exactly when the two middle data bits differ.
The circuit bounds below count only NAND gates, not the input wires.
-/

open Cslib.Circuits

example (x : Fin 1 → Bool) : lookupBit 0 x = x 0 := rfl

example (a b c d : Bool) : lookupBit 2 ![a, b, c, d, false, true] = b := by decide +revert +kernel

example (a b c d : Bool) : lookupBit 2 ![a, b, c, d, true, false] = c := by decide +revert +kernel

example : ∃ c : Circuit ⟨Unit, fun _ => 2⟩ 3 1,
    c.Computes (fun _ v => !(v 0 && v 1)) (single (lookupBit 1)) ∧ c.size ≤ 4 :=
  exists_lookupBit_nand_circuit_tree_bound 1

example : ∃ c : Circuit ⟨Unit, fun _ => 2⟩ 6 1,
    c.Computes (fun _ v => !(v 0 && v 1)) (single (lookupBit 2)) ∧ c.size ≤ 16 :=
  exists_lookupBit_nand_circuit 2 (by decide)
