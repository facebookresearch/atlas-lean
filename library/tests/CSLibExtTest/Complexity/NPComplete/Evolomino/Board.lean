/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.Evolomino.Board

/-! # Boundary cases for the reduction to EVOLOMINO -/

namespace CSLibExtTest.Complexity.NPComplete.Evolomino.Layout

open MetaMathlibExt.Complexity.NPComplete.Evolomino
open MetaMathlibExt.Complexity.NPComplete.Evolomino.Layout
open MetaMathlibExt.BitstringEncoding (bitEncode)

private theorem accepts (f : Formula) : evolominoDec (bitEncode (board f)) = true ↔ sat f := by
  simp only [evolominoDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, correct]

-- Without clauses, the extra spines still give a genuine arrow, even with no variables.
private def empty : Formula := ⟨0, 0, fun _ _ _ => False⟩

example : (board empty).2 = [[(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)]] := rfl

example : evolominoDec (bitEncode (board empty)) = true :=
  (accepts _).mpr ⟨fun _ => false, by simp [empty]⟩

-- A clause with no literals cannot put a domino before its terminal triple.
example : evolominoDec (bitEncode (board ⟨1, 1, fun _ _ _ => False⟩)) = false := by
  rw [← Bool.not_eq_true, accepts]
  rintro ⟨a, ha⟩
  obtain ⟨j, _, h⟩ := ha 0 (by decide)
  exact h

-- Two clauses demanding opposite truth values cannot both use the same variable.
private def units (b : Bool) : Formula :=
  ⟨1, 2, fun i _ sign => sign = if i = 0 then false else b⟩

example : evolominoDec (bitEncode (board (units true))) = false := by
  rw [← Bool.not_eq_true, accepts]
  rintro ⟨a, ha⟩
  obtain ⟨j, hj, h⟩ := ha 0 (by decide)
  obtain ⟨k, hk, h'⟩ := ha 1 (by decide)
  simp [units] at hj hk h h'
  subst j k
  simp_all

-- Repeating a negative unit instead allows the same available slot on both spines.
example : evolominoDec (bitEncode (board (units false))) = true := by
  apply (accepts _).mpr
  exact ⟨fun _ => false, fun i _ => ⟨0, by decide, by simp [units]⟩⟩

end CSLibExtTest.Complexity.NPComplete.Evolomino.Layout
