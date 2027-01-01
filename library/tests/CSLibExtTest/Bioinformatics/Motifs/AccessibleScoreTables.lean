/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.AccessibleScoreTables

/-!
# Tests of the table functions

Replacing the target of a table, and the test for well-formed tables.
-/

open Cslib.Bioinformatics.Motifs.PWM Computability

-- Successor and zero targets of an encoded table.
example : natTableSucc (encodeNatTable [(1, 2), (0, 3)] 4) = encodeNatTable [(1, 2), (0, 3)] 5 :=
  natTableSucc_encode _ _

example : natTableZero (encodeNatTable [(1, 2)] 4) = encodeNatTable [(1, 2)] 0 :=
  natTableZero_encode _ _

-- Well-formed encodings pass the test, and exactly those do.
example : tabValid (encodeNatTable [(2, 5), (0, 1)] 4) = true := tabValid_encode _ _

example : tabValid [true] = false := by decide

example (x : List Bool) : tabValid x = true ↔ (decodeNatTable x).isSome = true := tabValid_iff x

-- A table encoding has a canonical numeral for the target and for each entry.
example : tabValid (encodeNatTable [] 0) = true := tabValid_encode _ _
