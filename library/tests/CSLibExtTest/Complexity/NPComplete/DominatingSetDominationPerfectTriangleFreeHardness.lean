/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Hardness and boundary cases for domination perfect triangle-free graphs -/

open MetaMathlibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFree
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : Cslib.Complexity.NPHard dominatingSetDominationPerfectTriangleFreeDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
    satDec_polyManyOneRed_dominatingSetDominationPerfectTriangleFree

-- Distinguish a missing formula, a formula with no clauses, and one with an empty clause.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    dominatingSetDominationPerfectTriangleFreeDec (f []) = false ∧
    dominatingSetDominationPerfectTriangleFreeDec (f (encodeCNF [])) = true ∧
    dominatingSetDominationPerfectTriangleFreeDec (f (encodeCNF [[]])) = false := by
  obtain ⟨f, poly, correct⟩ := satDec_polyManyOneRed_dominatingSetDominationPerfectTriangleFree
  refine ⟨f, poly, ?_⟩
  rw [← correct, ← correct, ← correct]
  refine ⟨satDec_of_decodeCNF_eq_none rfl, (satDec_encodeCNF []).mpr ⟨fun _ => false, by simp⟩, ?_⟩
  rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  simp [CNFSat]
