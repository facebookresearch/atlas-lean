/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutationHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# SAT reduces to MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION: tests

The code of one set of two rows has width `2`. The map from graph instances to codes is checked on
the two graphs with two vertices, for a clique of two vertices, and on malformed input. NP-hardness
follows from the reduction.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumTrellisComplexityPermutationHardness

open Cslib.Complexity Cslib.Complexity.Karp Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MinimumTrellisComplexityPermutation

-- The code of the set `{0, 1}`: the columns of the pairs `00`, `01`, `10` and `11`, twice.
example : code 2 [()] (fun _ => [0, 1]) 2 = (8, [[true, true, true, false, true, true, true, false],
    [false, true, true, true, false, true, true, true]], 2) := by decide

-- It has width at most `2`.
example : MinimumTrellisComplexityPermutationFeasible (code 2 [()] (fun _ => [0, 1]) 2) :=
  feasible_code_iff.mpr ⟨fun _ => 0, fun _ =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_range 2).le⟩

-- It does not have width at most `1`: both rows are alive when the set is placed.
example : ¬MinimumTrellisComplexityPermutationFeasible (code 2 [()] (fun _ => [0, 1]) 1) := by
  intro h
  obtain ⟨time, ht⟩ := feasible_code_iff.mp h
  have hsub : ({0, 1} : Finset ℕ) ⊆ alive 2 [()] (fun _ => [0, 1]) time (time ()) := by
    intro r hr
    have hr' : r < 2 ∧ r ∈ [0, 1] := by
      rcases Finset.mem_insert.mp hr with rfl | hr
      · decide
      · rw [Finset.mem_singleton.mp hr]
        decide
    exact mem_alive.mpr ⟨hr'.1, ⟨(), by simp, le_rfl, hr'.2⟩, (), by simp, le_rfl, hr'.2⟩
  have := (Finset.card_le_card hsub).trans (ht _)
  simp at this

-- The number of edges to be found is `m`, or out of reach when `n < k` or `m` is too large.
example : quota (3, [(0, 1), (1, 2)], 2, 1) = 1 ∧ quota (3, [(0, 1), (1, 2)], 4, 1) = 3 ∧
    quota (3, [(0, 1), (1, 2)], 2, 5) = 3 := by decide

-- The attachments of the edges `01` and `12` to a hub of `4 + 3` rows.
example : attachments 4 3 [(0, 1), (1, 2)] =
    [(1, [0, 1, 4]), (2, [1, 2, 5]), (3, [0, 1, 2, 3]), (4, [4, 5, 6])] := by decide

-- Two adjacent vertices form a clique of two vertices: a yes-instance.
example : minimumTrellisComplexityPermutationDec (reduce (encodeKG 2 2 [true])) = true := by
  rw [← reduce_correct, cliqueDec, kgDec_encodeKG_eq_true]
  refine ⟨by decide, Finset.univ, ?_, by decide⟩
  intro a _ b _ hab
  refine ⟨hab, ?_⟩
  revert a b
  decide

-- Two vertices that are not adjacent do not: a no-instance.
example : minimumTrellisComplexityPermutationDec (reduce (encodeKG 2 2 [false])) = false := by
  rw [← reduce_correct, cliqueDec, ← Bool.not_eq_true, kgDec_encodeKG_eq_true]
  rintro ⟨-, s, hs, hcard⟩
  obtain rfl : s = Finset.univ := Finset.eq_univ_of_card s hcard
  exact absurd (hs (Finset.mem_coe.mpr (Finset.mem_univ 0)) (Finset.mem_coe.mpr
    (Finset.mem_univ 1)) (by decide)).2 (by decide)

-- Strings that encode no graph instance go to no-instances: the empty string, and an instance on
-- two vertices without its adjacency bit.
example : minimumTrellisComplexityPermutationDec (reduce []) = false :=
  rejects_unparsed rfl

example : minimumTrellisComplexityPermutationDec (reduce (encodeKG 2 2 [])) = false :=
  rejects_unparsed (by decide)

-- MINIMUM TRELLIS COMPLEXITY UNDER COORDINATE PERMUTATION is NP-hard.
example : NPHard minimumTrellisComplexityPermutationDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_minimumTrellisComplexityPermutation

end CSLibExtTest.Complexity.NPComplete.MinimumTrellisComplexityPermutationHardness
