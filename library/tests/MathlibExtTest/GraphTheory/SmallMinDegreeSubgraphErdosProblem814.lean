/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.SmallMinDegreeSubgraphErdosProblem814
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-! # Checks for small subgraphs of large minimum degree -/

namespace MathlibExtTest.GraphTheory.SmallMinDegreeSubgraph

open SimpleGraph MathlibExt.GraphTheory.SmallMinDegreeSubgraphErdosProblem814Wanted

-- For `k = 2` the bound asks for `n + 1` edges. A four-cycle has only four, and no proper vertex
-- set of it induces minimum degree `2`, so one edge less does not suffice.
example : (cycleGraph 4).edgeSet.ncard = 4 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  decide

example : ¬ ∃ S : Finset (Fin 4), S.Nonempty ∧ S.card < 4 ∧
    ∀ v ∈ S, 2 ≤ (S.filter ((cycleGraph 4).Adj v)).card := by
  decide

open Classical in
-- The case `k = 2` with its edge bound written out.
example : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ G : SimpleGraph (Fin n),
    n + 1 ≤ G.edgeSet.ncard → ∃ S : Finset (Fin n), S.Nonempty ∧ (S.card : ℝ) ≤ (1 - c) * n ∧
      ∀ v ∈ S, 2 ≤ (S.filter (G.Adj v)).card := by
  obtain ⟨c, hc, h⟩ := smallMinDegreeSubgraph_holds 2 le_rfl
  exact ⟨c, hc, fun n hn G hG => h n hn G (by simpa using hG)⟩

open Classical in
-- For `k = 3` a complete graph on five vertices is above the bound, so the set found is proper.
example : ∃ S : Finset (Fin 5), S.Nonempty ∧ S.card < 5 ∧
    ∀ v ∈ S, 3 ≤ (S.filter ((⊤ : SimpleGraph (Fin 5)).Adj v)).card := by
  obtain ⟨c, hc, h⟩ := smallMinDegreeSubgraph_holds 3 (by decide)
  obtain ⟨S, hS, hle, hdeg⟩ := h 5 (by decide) ⊤ (by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
    decide)
  refine ⟨S, hS, ?_, fun v hv => by convert hdeg v hv⟩
  have : (S.card : ℝ) < 5 := by
    push_cast at hle
    linarith
  exact_mod_cast this

/--
info: 'MathlibExt.GraphTheory.SmallMinDegreeSubgraphErdosProblem814Wanted.smallMinDegreeSubgraph_holds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms smallMinDegreeSubgraph_holds

end MathlibExtTest.GraphTheory.SmallMinDegreeSubgraph
