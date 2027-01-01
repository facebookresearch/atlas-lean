/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetChordalGraphs
import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphs
import CSLibExt.Computability.Complexity.DenseToBinary

/-! Boundary cases for the same polynomial-time map, including invalid inputs. -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.DominatingSetChordalGraphs

-- The converter's fallback decodes to a chordal graph, but budget one on zero
-- vertices is invalid even when no split certificate is required.
open Cslib.Complexity.Karp (noKG)
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DominatingSet (DominatingSetInstance)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs.Reduction

example : dominatingSetChordalGraphsDec (convert noKG) = false := by
  change dominatingSetChordalGraphsDec (bitEncode ((0, [], 1) : DominatingSetInstance)) = false
  simp [dominatingSetChordalGraphsDec, WellFormed]

-- The empty conjunction and the conjunction of one empty clause both have zero
-- literal occurrences. An extra bit after the empty conjunction is not a formula.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    dominatingSetChordalGraphsDec (f (encodeCNF [])) = true ∧
    dominatingSetChordalGraphsDec (f (encodeCNF [[]])) = false ∧
    dominatingSetChordalGraphsDec (f [false, true]) = false := by
  obtain ⟨f, hf, eq⟩ := satDec_polyManyOneRed_dominatingSetChordalGraphs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← eq, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← eq, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← eq]
    exact satDec_of_decodeCNF_eq_none rfl
