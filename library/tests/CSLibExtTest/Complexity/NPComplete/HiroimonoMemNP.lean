/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HiroimonoMemNP

/-!
# The HIROIMONO verifier on signed coordinates

A single stone with a negative coordinate needs no move. Two distinct codes for that same
stone do not make a well-formed puzzle. The same polynomial-time verifier must handle both.
-/

namespace CSLibExtTest.Complexity.NPComplete.HiroimonoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Hiroimono

private def single : HiroimonoInstance := [((1, 3), (1, 1))]

private def repeated : HiroimonoInstance := [((1, 3), (1, 1)), ((0, 2), (0, 0))]

private theorem acceptsSingle : hiroimonoDec (bitEncode single) = true := by
  simp only [hiroimonoDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, single, stones], stones single, .refl _, ?_⟩
  intro k hk
  simp [stones, single] at hk

private theorem rejectsRepeated : hiroimonoDec (bitEncode repeated) = false := by
  simp only [hiroimonoDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, nd⟩, -⟩
  have h : stones repeated = [(-2, 0), (-2, 0)] := by decide
  simp [h] at nd

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode single).length ∧ V (bitEncode single, w)) ∧
    ¬∃ w : List Bool, w.length ≤ p.eval (bitEncode repeated).length ∧ V (bitEncode repeated, w) := by
  obtain ⟨p, V, hV, spec⟩ := hiroimono_mem_NP
  refine ⟨p, V, hV, (spec _).mp acceptsSingle, ?_⟩
  rw [← spec, rejectsRepeated]
  decide

end CSLibExtTest.Complexity.NPComplete.HiroimonoMemNP
