/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteHardness
import CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction from SAT to SIMPLE MAX CUT on co-bipartite graphs

The constructed graphs are written out in small cases, and thresholds are checked on both sides of
the maximum cut.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite

open MetaMathlibExt.BitstringEncoding (bitEncode)
open MaxCut (MaxCutInstance MaxCutFeasible)
open Cslib.Complexity Cslib.Complexity.Karp

example : NPComplete simpleMaxCutCoBipartiteDec :=
  .mk simpleMaxCutCoBipartite_mem_NP (.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_simpleMaxCutCoBipartite)

-- The cliques are `{0, 1}` and `{2, 3, 4, 5}`, and `2` is joined to both ends of the pair `(0, 1)`.
example : gadget 2 [(0, 1)] 0 =
    (6, [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4), (2, 5), (3, 5), (4, 5)], 6) := rfl

-- Listing the pair `(0, 1)` cancels the edge between `0` and `1`, so the maximum cut is `6`.
example : MaxCutFeasible (gadget 2 [(0, 1)] 0) ∧ ¬MaxCutFeasible (gadget 2 [(0, 1)] 1) := by
  have h (k : ℕ) := (feasible_iff (gadget_wellFormed (c := 2) (A := [(0, 1)]) (by decide) k).1).trans
    (gadget_cut (by decide) k)
  rw [h, h]
  refine ⟨⟨fun _ => false, by decide⟩, ?_⟩
  rintro ⟨a, ha⟩
  change 1 + score a [(0, 1)] ≤ score a [(0, 1)] at ha
  omega

private theorem feasible_charges {n k : ℕ} {P Q : List Edge}
    (hA : ∀ e ∈ charges n P Q, e.1 < e.2 ∧ e.2 < n + 1) (h : (below n).Perm (P ++ Q)) :
    MaxCutFeasible (gadget (n + 1) (charges n P Q) k) ↔ ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧
      S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → (u, v) ∈ P := by
  rw [feasible_iff (gadget_wellFormed hA k).1, gadget_cut hA, clique_iff h]

-- Two adjacent vertices form a clique.
example : MaxCutFeasible (gadget 3 (charges 2 [(0, 1)] []) 2) :=
  (feasible_charges (by decide) (by decide)).mpr ⟨{0, 1}, by decide, rfl, by decide⟩

-- Without the edge, the largest cliques are single vertices.
example : MaxCutFeasible (gadget 3 (charges 2 [] [(0, 1)]) 1) :=
  (feasible_charges (by decide) (by decide)).mpr ⟨{0}, by decide, rfl, by decide⟩

example : ¬MaxCutFeasible (gadget 3 (charges 2 [] [(0, 1)]) 2) := by
  rw [feasible_charges (by decide) (by decide)]
  rintro ⟨S, hS, hk, hP⟩
  obtain rfl : S = Finset.range 2 :=
    Finset.eq_of_subset_of_card_le (fun v hv => Finset.mem_range.mpr (hS v hv)) (by simp [hk])
  simpa using hP 0 (by decide) 1 (by decide)

-- Strings that encode no formula go to a graph with one edge and the threshold `2`.
example : gadget 1 (charges 0 [] []) 1 = (3, [(1, 2)], 2) := rfl

example : simpleMaxCutCoBipartiteDec (bitEncode ((3, [(1, 2)], 2) : MaxCutInstance)) = false :=
  (target_correct (k := 1) (n := 0) (bs := []) rfl).symm.trans cliqueDec_noKG

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite
