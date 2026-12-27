/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
import CSLibExt.Complexity.NPComplete.BipartiteContraction
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reduction to BIPARTITE CONTRACTION

The same polynomial-time map separates opposing unit clauses from a satisfiable pair
and rejects every malformed input.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.BipartiteContraction

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    bipartiteContractionDec (f (encodeCNF [[(1, true)], [(2, false)]])) = true ∧
    bipartiteContractionDec (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    ∀ x, decodeCNF x = none → bipartiteContractionDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_bipartiteContraction
  refine ⟨f, hf, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun i => decide (i = 1), ?_⟩
    simp
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have a := hv [(1, true)] (by simp)
    have b := hv [(1, false)] (by simp)
    simp at a b
    simp [a] at b
