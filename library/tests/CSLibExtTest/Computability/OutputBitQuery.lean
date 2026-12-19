/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.OutputBitQuery

open Cslib.Computability

-- Check the first bit, a trailing zero bit, the first missing index, and an index past it.
example :
    let q := outputBitQuery id
    let x := [true, false]
    q (x, 0, false) = true ∧ q (x, 1, false) = false ∧ q (x, 1, true) = true ∧
    q (x, 2, true) = false ∧ q (x, 2, false) = false ∧ q (x, 9, true) = false := by decide

-- No data-bit probe distinguishes an empty output from a single zero; a range probe does.
example (x : List Bool) :
    (∀ i, outputBitQuery (fun _ ↦ []) (x, i, false) =
      outputBitQuery (fun _ ↦ [false]) (x, i, false)) ∧
    outputBitQuery (fun _ ↦ []) (x, 0, true) ≠ outputBitQuery (fun _ ↦ [false]) (x, 0, true) := by
  exact ⟨fun i ↦ by cases i <;> rfl, Bool.false_ne_true⟩

-- Use the forward implication for an actual variable-length function.
example : Computable (outputBitQuery List.reverse) :=
  (computable_iff_outputBitQuery List.reverse).mp Computable.list_reverse

-- A query for appending a zero suffices to compute the entire extended string.
example (hq : Computable (outputBitQuery (fun x ↦ x ++ [false]))) :
    Computable (fun x : List Bool ↦ x ++ [false]) :=
  (computable_iff_outputBitQuery _).mpr hq
