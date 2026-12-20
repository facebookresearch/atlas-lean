/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CliqueCover
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# The SAT reduction and boundary cases for CLIQUE COVER
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CliqueCover

-- The same polynomial-time map rejects every undecodable SAT input.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.decodeCNF x = none → cliqueCoverDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_cliqueCover
  exact ⟨f, hf, fun x hx => (h x).symm.trans
    (Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none hx)⟩

-- Either orientation suffices for one clique on two vertices.
example : cliqueCoverDec (bitEncode ((2, [(1, 0)], 1) : CliqueCoverInstance)) = true := by
  simp only [cliqueCoverDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], fun _ => 0, ?_⟩
  change ∀ i j : Fin 2, i ≠ j → _ → _
  intro i j hij _
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine ⟨hij, ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

-- Listing both orientations is malformed, even with a spare label.
example : cliqueCoverDec (bitEncode ((2, [(0, 1), (1, 0)], 2) : CliqueCoverInstance)) = false := by
  simp [cliqueCoverDec, WellFormed]
