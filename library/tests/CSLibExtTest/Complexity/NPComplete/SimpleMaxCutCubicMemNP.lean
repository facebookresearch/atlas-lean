/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutCubicMemNP

/-!
# Tests for the cubic SIMPLE MAX CUT verifier

Color `K₄` by vertex number, and separate vertices `0, 1` from `2, 3`. The four crossing
edges are deliberately supplied in reverse order.
-/

namespace CSLibExtTest.Complexity.NPComplete.SimpleMaxCutCubicMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaxCut (MaxCutInstance)
open MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCubic

private def edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
private def inst : MaxCutInstance := (4, edges, 4)
private def witness : Cert :=
  ([(1, 3), (1, 2), (0, 3), (0, 2)], edges, List.replicate 4 (0, 1),
    [(0, 1, 2, 3), (1, 0, 2, 3), (2, 0, 1, 3), (3, 0, 1, 2)])

private theorem accepts : check inst witness = true := by decide

example : verify (bitEncode inst, bitEncode witness) = true :=
  (verify_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)).trans accepts

-- A repeated crossing edge, an isolated fifth vertex and a false neighbor each fail a check.
example : check inst ([(1, 3), (1, 2), (0, 3), (0, 3)], witness.2) = false := by decide
example : check (5, edges, 4) witness = false := by decide
example : row edges (0, 1, 2, 0) = false := by decide
example : row ((0, 4) :: edges) (0, 1, 2, 3) = false := by decide
example : verify (bitEncode inst, [true]) = false := by
  have h : bitDecode (α := Cert) [true] = none := rfl
  simp [verify, h]

-- The public theorem provides bounded witnesses and rejects malformed inputs.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w, w.length ≤ p.eval (bitEncode inst).length ∧ V (bitEncode inst, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval 1 → V ([true], w) = false) := by
  obtain ⟨p, V, hV, h⟩ := simpleMaxCutCubic_mem_NP
  refine ⟨p, V, hV, (h _).mp ?_, fun w hw => ?_⟩
  · simpa only [simpleMaxCutCubicDec, bitDecode_bitEncode, decide_eq_true_eq] using
      check_sound accepts
  · have hd : bitDecode (α := MaxCutInstance) [true] = none := rfl
    by_contra! hv
    have ha := (h [true]).mpr ⟨w, hw, by simpa using hv⟩
    simp [simpleMaxCutCubicDec, hd] at ha

end CSLibExtTest.Complexity.NPComplete.SimpleMaxCutCubicMemNP
