/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Complexity.TotalAvoid

/-!
# Tests of range avoidance on encoded gate lists

The only answer to the circuit with no input and the constant output `1` is `0`. The only answer
to the identity circuit on one input, which has no extra output, is `1`, and so is the only answer
to the string `1`, which describes no circuit.
-/

namespace CSLibExtTest.Computability.Complexity.TotalAvoid

open Cslib.Circuits Cslib.KortenHardTruthTableWanted Cslib.RangeAvoidanceWanted
open Cslib.SearchProblemsWanted MetaMathlibExt.BitstringEncoding

-- No input, and the constant gate `1` as the only output.
example (y : List Bool) :
    totalAvoid (bitEncode (α := CircuitDescription) (([], [true]), [([true], [], [])], [[]])) y =
      true ↔ y = [false] := by
  rw [totalAvoid_of_some
    (I := ⟨0, 1, ⟨.gate .empty ⟨.const true, Fin.elim0⟩, fun j => [.gate 0][j]⟩⟩)
    (by rw [bitDecode_bitEncode]; rfl), ite_eq_left rfl]
  constructor
  · rintro ⟨hy, h⟩
    match y, hy with
    | [true], _ => exact absurd rfl (h Fin.elim0)
    | [false], _ => rfl
  · rintro rfl
    exact ⟨rfl, fun _ => (by decide : [true] ≠ [false])⟩

-- One input, which is also the only output.
example (y : List Bool) :
    totalAvoid (bitEncode (α := CircuitDescription) (([true], [true]), [], [[]])) y =
      true ↔ y = [true] := by
  rw [totalAvoid_of_some (I := ⟨1, 1, ⟨.empty, fun j => [.input 0][j]⟩⟩)
    (by rw [bitDecode_bitEncode]; rfl), ite_eq_right (by decide)]

-- The string `1` does not decode as a description.
example (y : List Bool) : totalAvoid [true] y = decide (y = [true]) := totalAvoid_of_none rfl y

-- Every input has an answer, and one polynomial bounds the lengths of all answers.
example : (∀ x, ∃ y, totalAvoid x y = true) ∧
    ∃ p : Polynomial ℕ, ∀ x y, totalAvoid x y = true → y.length ≤ p.eval x.length :=
  have h := (mem_tfSigma2P_iff _).mp totalAvoid_mem_tfSigma2P
  ⟨h.1, h.2.1⟩

end CSLibExtTest.Computability.Complexity.TotalAvoid
