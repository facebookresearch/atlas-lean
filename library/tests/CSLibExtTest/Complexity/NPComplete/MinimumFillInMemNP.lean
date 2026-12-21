/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumFillInMemNP
import Mathlib.Data.List.FinRange

/-!
# Tests for MINIMUM FILL-IN membership

An edgeless graph needs no fill regardless of the binary vertex count. A four-cycle needs
only one diagonal. The verifier must reject a repeated input edge even with budget to spare.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumFillInMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumFillIn

private def emptyGraph (n : ℕ) : MinimumFillInInstance := (n, [], 0)
private def square : MinimumFillInInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 1)
private def repeated : MinimumFillInInstance := (2, [(0, 1), (0, 1)], 5)

private theorem noEdges (n : ℕ) : minimumFillInDec (bitEncode (emptyGraph n)) = true := by
  simp only [minimumFillInDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, emptyGraph], List.finRange n, List.Perm.refl _, [], by simp,
    le_rfl, by simp, ?_⟩
  simp [GraphAug, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, emptyGraph]

private theorem diagonal : minimumFillInDec (bitEncode square) = true := by
  simp only [minimumFillInDec, bitDecode_bitEncode, decide_eq_true_eq]
  unfold square
  refine ⟨by unfold WellFormed; decide, List.finRange 4, List.Perm.refl _, [(1, 3)],
    by decide, le_rfl, by decide, ?_⟩
  intro v a b ab va vb
  have later (x y : Fin 4) (h : (List.finRange 4).idxOf x < (List.finRange 4).idxOf y) :
      x.val < y.val := by simpa only [List.idxOf_finRange] using h
  have ha : 0 < a.val := Nat.zero_le _ |>.trans_lt (later v a va)
  have hb : 0 < b.val := Nat.zero_le _ |>.trans_lt (later v b vb)
  intro _ _
  simp only [GraphAug, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    List.mem_append, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
  omega

example : ∃ (p : Polynomial ℕ) (f : List Bool × List Bool → Bool), IsPolyTime f ∧
    (∀ n, ∃ w : List Bool, w.length ≤ p.eval (bitEncode (emptyGraph n)).length ∧
      f (bitEncode (emptyGraph n), w)) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode square).length ∧ f (bitEncode square, w)) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode repeated).length ∧ f (bitEncode repeated, w) := by
  obtain ⟨p, f, poly, spec⟩ := minimumFillIn_mem_NP
  refine ⟨p, f, poly, fun n => (spec _).mp (noEdges n), (spec _).mp diagonal, ?_⟩
  rw [← spec]
  simp [minimumFillInDec, WellFormed, repeated]

end CSLibExtTest.Complexity.NPComplete.MinimumFillInMemNP
