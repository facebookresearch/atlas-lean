/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TreewidthCoBipartiteHardness
import CSLibExt.Complexity.NPComplete.TreewidthCoBipartiteMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction of SAT to TREEWIDTH OF CO-BIPARTITE GRAPHS
-/

namespace CSLibExtTest.Complexity.NPComplete.TreewidthCoBipartiteHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite
open Cslib.Complexity Cslib.Complexity.Karp

-- The two halves of NP-completeness are about the same language.
example : NPComplete treewidthCoBipartiteDec :=
  ⟨treewidthCoBipartite_mem_NP, NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_treewidthCoBipartite⟩

-- One vertex and `k = 1`. With the added vertex there are two blocks of three vertices and eight
-- right vertices. The only right vertices not joined to the block of `x` are the two `((y, y), c)`
-- with `y ≠ x`.
example : ((target 1 1 []).1, (target 1 1 []).2.1.length, (target 1 1 []).2.2) =
    (14, 15 + 28 + 6 * 6, 11) := by
  decide +kernel

-- The edge `(0, 1)` of a graph on two vertices. For `c = k = 2`, the right vertex of the pair
-- `(0, 1)` is not joined to the block of the added vertex `2`. The right vertex of the non-edge
-- `(0, 2)` is joined to the block of `1`, but only for `c = 2`.
example : cross 2 2 [(0, 1)] 2 (2 + 3 * (1 + 3 * 0)) = false := by decide
example : cross 2 2 [(0, 1)] 1 (2 + 3 * (2 + 3 * 0)) = true := by decide
example : cross 2 2 [(0, 1)] 1 (1 + 3 * (2 + 3 * 0)) = false := by decide

private theorem accepts_target_iff {n k : ℕ} {es : List (ℕ × ℕ)} (hk : k ≤ n) :
    treewidthCoBipartiteDec (bitEncode (target n k es)) = true ↔
      ∃ S : Finset (Fin (n + 1)), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → (u.val, v.val) ∈ es := by
  simp only [treewidthCoBipartiteDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact (and_iff_right wellFormed_target).trans (feasible_target hk)

example : treewidthCoBipartiteDec (bitEncode (target 2 2 [(0, 1)])) = true :=
  (accepts_target_iff le_rfl).mpr ⟨{0, 1}, by decide, by decide⟩

-- Without the edge there is no clique of size two. The added vertex does not help.
example : treewidthCoBipartiteDec (bitEncode (target 2 2 [])) = false :=
  Bool.eq_false_iff.mpr <| (accepts_target_iff le_rfl).not.mpr fun ⟨S, hS, h⟩ => by
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hS
    rcases lt_or_gt_of_ne huv with hlt | hlt
    · exact List.not_mem_nil (h u (by simp) v (by simp) hlt)
    · exact List.not_mem_nil (h v (by simp) u (by simp) hlt)

-- The empty clique: a single vertex and the bound zero.
example : build (encodeKG 0 0 []) = (1, [], 0) := by decide +kernel

-- A missing header, a missing pair bit, and a clique larger than the graph.
example : build [] = reject := by decide +kernel
example : build (encodeKG 1 2 []) = reject := by decide +kernel
example : build (encodeKG 1 0 []) = reject := by decide +kernel

example : treewidthCoBipartiteDec (bitEncode reject) = false := by
  simp only [treewidthCoBipartiteDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => (h.1.1.2 (0, 0) (by simp [reject])).2.2.1 rfl

end CSLibExtTest.Complexity.NPComplete.TreewidthCoBipartiteHardness
