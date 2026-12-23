/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.AchromaticNumberCoBipartiteHardness
import CSLibExt.Complexity.NPComplete.AchromaticNumberCoBipartiteMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the reduction from SAT to ACHROMATIC NUMBER of complements of bipartite graphs

The public statement, one reduction on accepted and rejected formulas, and the constructed graph
for a single pair of vertices.
-/

namespace CSLibExtTest.Complexity.NPComplete.AchromaticNumberCoBipartiteHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber (AchromaticNumberFeasible)
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite

-- Membership in NP and the reduction have the same decision problem.
example : Cslib.Complexity.NPComplete achromaticNumberCoBipartiteDec :=
  .mk achromaticNumberCoBipartite_mem_NP (.of_polyManyOneRed
    Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_achromaticNumberCoBipartite)

-- One polynomial-time map accepts the empty conjunction, and rejects a single empty clause and a
-- bit string that encodes no formula.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    achromaticNumberCoBipartiteDec (f (encodeCNF [])) = true ∧
    achromaticNumberCoBipartiteDec (f (encodeCNF [[]])) = false ∧
    achromaticNumberCoBipartiteDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_achromaticNumberCoBipartite
  refine ⟨f, hp, ?_⟩
  rw [← hf, ← hf, ← hf, satDec_encodeCNF, Bool.eq_false_iff]
  refine ⟨⟨fun _ => false, by simp⟩, fun h => ?_, satDec_of_decodeCNF_eq_none rfl⟩
  have := (satDec_encodeCNF [[]]).mp h
  simp [CNFSat] at this

-- The question whether two of three vertices contain the pair `(0, 1)`. The cliques are
-- `0, 1, 2, 3` and `4, 5, 6, 7`. The vertex `4` stands for the pair, so it is joined to the vertex
-- `2`, and there is no other edge between the cliques.
example : target 3 2 1 [(0, 1)] = (8, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4),
    (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)], 5) := by decide

-- They do: `0` and `1` share their colors with the vertices `5` and `6`, and `4` has a new color.
example : AchromaticNumberFeasible (target 3 2 1 [(0, 1)]) := by
  refine ⟨5, le_rfl, [0, 1, 2, 3, 4, 0, 1, 3], rfl, ?_, ?_, by decide, ?_⟩
  · intro v hv
    change v < 8 at hv
    interval_cases v <;> decide
  · intro x hx
    exact ⟨x, show x < 8 by omega, by interval_cases x <;> decide⟩
  · intro x hx y hy hne
    interval_cases x <;> interval_cases y <;> first | contradiction | decide

-- One vertex does not contain the pair.
example : ¬AchromaticNumberFeasible (target 3 1 1 [(0, 1)]) := fun h => by
  obtain ⟨S, -, hS, E, hE, hE', hin⟩ :=
    densest_of_feasible (n := 2) ⟨by simp, by simp⟩ (by decide) (by decide) (by decide) h
  obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le Nat.one_pos hE')
  obtain rfl : e = (0, 1) := by simpa using hE.subset he
  exact absurd (Finset.card_le_one.mp hS.le _ (hin _ he).1 _ (hin _ he).2) (by decide)

-- For more vertices than there are, the result is not a well-formed instance.
example : ofDensest ([true, true], 1, [], 2, 1) = (0, [], 0) := by decide

end CSLibExtTest.Complexity.NPComplete.AchromaticNumberCoBipartiteHardness
