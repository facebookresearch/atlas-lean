/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.GIInNPCoAM

/-!
# Directed isomorphism on sparse edge lists

The examples distinguish a directed fork from its reversal, relabel a loop, and ignore an edge
whose endpoint is outside the vertex set. The last assertion holds for arbitrary vertex counts,
without enumerating isolated vertices.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM.Tests

open MetaMathlibExt.BitstringEncoding

private def input (n : ℕ) (es fs : List (ℕ × ℕ)) := bitEncode (n, es, fs)

/-- The empty input is not an encoding of a pair of graphs. -/
public theorem empty_input_rejected : graphIsoDec [] = false := rfl

example : graphIsoDec (input 2 [(0, 0)] [(1, 1)]) = true := by
  simp only [input, graphIsoDec, bitDecode_bitEncode, decide_eq_true_eq]
  let e := Equiv.swap (0 : Fin 2) 1
  exact ⟨e, e.bijective, by decide⟩

example : graphIsoDec (input 3 [(0, 1), (0, 2)] [(1, 0), (2, 0)]) = false := by
  simp only [input, graphIsoDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  decide

example (n : ℕ) : graphIsoDec (input n [(n, 0)] []) = true := by
  simp only [input, graphIsoDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨id, Function.bijective_id, fun a b => ?_⟩
  change ((a.val, b.val) ∈ [(n, 0)]) ↔ (a.val, b.val) ∈ []
  simp [ne_of_lt a.isLt]

example : graphIsoDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
    graphIsoDec ∈ Cslib.Complexity.Classes.coAM := graph_iso_in_np_coam

end MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM.Tests
