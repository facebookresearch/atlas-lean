/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CliqueThreeIntervalHardness
import CSLibExt.Complexity.NPComplete.CliqueThreeIntervalMemNP
import CSLibExt.Complexity.NPComplete.TwoSubdivisionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-!
# Tests for the reduction from SAT to CLIQUE on 3-interval graphs

Check the public theorem on satisfiable, unsatisfiable and malformed inputs, and the graph, its
intervals and the map on bit strings on small inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueThreeInterval

open BitstringEncoding Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open Cslib.Complexity.Karp (cliqueDec cliqueDec_noKG encodeKG kgDec_encodeKG_eq_true noKG)

-- With membership in NP, the reduction gives NP-completeness.
example : Cslib.Complexity.NPComplete cliqueThreeIntervalDec :=
  ⟨cliqueThreeInterval_mem_NP, Cslib.Complexity.NPHard.of_polyManyOneRed
    MetaMathlibExt.cook_levin_SAT_np_complete.2 satDec_polyManyOneRed_cliqueThreeInterval⟩

-- One map accepts the empty formula and a single literal, and rejects an empty clause, two
-- contradictory clauses and every string that encodes no formula.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    cliqueThreeIntervalDec (f (encodeCNF [])) = true ∧
    cliqueThreeIntervalDec (f (encodeCNF [[(0, true)]])) = true ∧
    cliqueThreeIntervalDec (f (encodeCNF [[]])) = false ∧
    cliqueThreeIntervalDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ∀ x, decodeCNF x = none → cliqueThreeIntervalDec (f x) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_cliqueThreeInterval
  refine ⟨f, hf, ?_, ?_, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩ <;>
    rw [← h]
  · rw [satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have h₁ := hv [(0, true)] (by simp)
    have h₂ := hv [(0, false)] (by simp)
    simp_all

-- The 2-subdivision of one edge is a path on four vertices, whose complement is a path.
example : coSubdivision 2 1 (fun _ => (0, 1)) = [(0, 1), (0, 3), (1, 2)] := by decide

-- Without edges the graph is complete.
example : coSubdivision 3 0 (fun _ => (0, 0)) = [(0, 1), (0, 2), (1, 2)] := by decide

-- For the path `0, 1, 2` the graph is the complement of the graph of `twoSubdivisionEdges`.
example : let es := [(0, 1), (1, 2)]
    let E := coSubdivision 3 2 fun i => es.getD i (0, 0)
    let F := MinimumCutLinearArrangementTwoSubdivisionPlanar.twoSubdivisionEdges 3 es
    ∀ u v : Fin 7, u ≠ v → (((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) ↔
      ¬((u.val, v.val) ∈ F ∨ (v.val, u.val) ∈ F)) := by decide

-- The intervals of the four vertices for one edge. Only the vertices `0` and `2`, `2` and `3`, and
-- `1` and `3` do not meet.
example : (List.range 4).map (fun w => List.ofFn (intervals 2 1 (fun _ => (0, 1)) w)) =
    [[(0, 0), (2, 3), (0, 0)], [(0, 1), (3, 3), (0, 1)],
      [(1, 1), (4, 4), (7, 7)], [(2, 2), (5, 5), (6, 6)]] := by decide

-- Two nonadjacent vertices with clique size one: the pair takes the new vertices `3` and `4`.
example : target (encodeKG 1 2 [false]) =
    (5, [(0, 1), (0, 2), (1, 2), (0, 4), (1, 3), (2, 3), (2, 4)], 3) := by decide

-- In that graph a clique size of one is accepted and a clique size of two is rejected.
example : cliqueThreeIntervalDec (bitEncode (target (encodeKG 1 2 [false]))) = true ∧
    cliqueThreeIntervalDec (bitEncode (target (encodeKG 2 2 [false]))) = false := by
  rw [← target_correct rfl, ← target_correct rfl, Bool.eq_false_iff, ne_eq, cliqueDec,
    kgDec_encodeKG_eq_true, kgDec_encodeKG_eq_true]
  refine ⟨⟨rfl, {0}, SimpleGraph.isNClique_one.mpr ⟨0, rfl⟩⟩, ?_⟩
  rintro ⟨-, s, hs⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.card_eq
  have h := (hs.isClique (by simp) (by simp) hab).2
  clear hs
  revert a b
  decide

-- A zero clique size in the empty graph becomes a positive clique size in a nonempty graph.
example : target (encodeKG 0 0 []) = (1, [], 1) := by decide

-- The no-instance used for malformed inputs stays a no-instance.
example : cliqueThreeIntervalDec (bitEncode (target noKG)) = false := by
  rw [noKG, ← target_correct rfl]
  exact cliqueDec_noKG

end MetaMathlibExt.Complexity.NPComplete.CliqueThreeInterval
