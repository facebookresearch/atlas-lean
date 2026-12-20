/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.SimpleGraph.MaderConnectedSubgraph

open SimpleGraph MathlibExt.Combinatorics.MatchingCutGirthWanted

-- The connectivity-only conclusion for the same witness and an arbitrary positive k.
open scoped Classical in
example {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k) (hd : 4 * (k : ℚ) ≤ avgDegree G) :
    ∃ H : G.Subgraph, H.coe.IsVertexConnected k := by
  obtain ⟨H, hc, -⟩ := G.exists_vertexConnected_subgraph_of_avgDegree_ge hk hd
  exact ⟨H, Nat.lt_trans k.lt_succ_self hc.1, fun D hD => hc.2 D (hD.trans k.lt_succ_self)⟩

-- The degree hypothesis admits equality: the complete graph on five vertices has average degree 4.
open scoped Classical in
example : ∃ H : (⊤ : SimpleGraph (Fin 5)).Subgraph,
    H.coe.IsVertexConnected 2 ∧ 2 < avgDegree H.coe := by
  have hd : avgDegree (⊤ : SimpleGraph (Fin 5)) = 4 := by
    rw [avgDegree, card_edgeFinset_top_eq_card_choose_two]
    norm_num [Nat.choose_two_right]
  obtain ⟨H, hc, ha⟩ := (⊤ : SimpleGraph (Fin 5)).exists_vertexConnected_subgraph_of_avgDegree_ge
    (k := 1) (by decide) (by rw [hd]; norm_num)
  refine ⟨H, hc, ?_⟩
  rw [hd] at ha
  rw [show (4 : ℚ) - 2 * (1 : ℕ) = 2 by norm_num] at ha
  exact ha
