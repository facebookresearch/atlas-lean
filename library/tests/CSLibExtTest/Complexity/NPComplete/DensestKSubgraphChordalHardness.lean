/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DensestKSubgraphChordalHardness

namespace MetaMathlibExt.Complexity.NPComplete.DensestKSubgraphChordal

open BitstringEncoding Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal

-- The two one-bit adjacency tables on two vertices give opposite answers.
example : transform (encodeKG 2 2 [true]) =
    bitEncode (14, graph 2 6 [(0, 1), (0, 1)], 14, 55) := by
  rw [transform_eq (by decide)]
  rfl

example : transform (encodeKG 2 2 [false]) =
    bitEncode ((2, [(0, 1)], 14, 55) : ℕ × List (ℕ × ℕ) × ℕ × ℕ) := by
  rw [transform_eq (by decide)]
  rfl

example : densestKSubgraphChordalDec (transform (encodeKG 2 2 [true])) = true := by
  rw [← transform_correct 2 2 _ (by decide), cliqueDec, kgDec_encodeKG_eq_true,
    CliqueCorrect.exists_natClique_iff]
  exact ⟨by decide, {0, 1}, by decide, by decide, by decide⟩

example : densestKSubgraphChordalDec (transform (encodeKG 2 2 [false])) = false := by
  rw [← transform_correct 2 2 _ (by decide), Bool.eq_false_iff, ne_eq, cliqueDec,
    kgDec_encodeKG_eq_true, ← CliqueCorrect.feasible_edges_iff (by decide)]
  rintro ⟨_, S, _, _, es, hs, hm, _⟩
  have h := hs.length_le
  change es.length ≤ 0 at h
  exact (by decide : ¬ (2 : ℕ).choose 2 ≤ 0) (hm.trans h)

-- Zero clauses and a malformed SAT input use the two small-target branches.
example : transform (reduceClique (Cslib.CookLevin.encodeCNF [])) = bitEncode small := by rfl
example : transform (reduceClique []) = [] := by rfl

end MetaMathlibExt.Complexity.NPComplete.DensestKSubgraphChordal
