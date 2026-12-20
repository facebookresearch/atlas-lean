/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedKDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MinimumKConnectedSubgraph (Graph WellFormed MinimumKConnectedSubgraphFeasible)

/-- For each fixed `K`, the decision problem accepts an encoded instance exactly when the
general instance with that `K` is well formed and feasible. -/
private theorem dec_bitEncode (K : ℕ) (i : MinimumKConnectedSubgraphFixedKInstance) :
    minimumKConnectedSubgraphFixedKDec K (bitEncode i) = true ↔
      WellFormed (withK K i) ∧ MinimumKConnectedSubgraphFeasible (withK K i) := by
  simp [minimumKConnectedSubgraphFixedKDec, bitDecode_bitEncode]

/-- `withK` inserts the fixed connectivity requirement before the edge budget. -/
example : withK 2 ((3, [(0, 1)], 1) : MinimumKConnectedSubgraphFixedKInstance) =
    (3, [(0, 1)], 2, 1) := rfl

/-- With `K = 1`, the single edge `0 - 1` is accepted with a budget of one edge. -/
example :
    minimumKConnectedSubgraphFixedKDec 1
        (bitEncode ((2, [(0, 1)], 1) : MinimumKConnectedSubgraphFixedKInstance)) = true := by
  refine (dec_bitEncode _ _).2 ?_
  show WellFormed (2, [(0, 1)], 1, 1) ∧ MinimumKConnectedSubgraphFeasible (2, [(0, 1)], 1, 1)
  have hE : (Graph ((2, [(0, 1)], 1, 1) :
      MinimumKConnectedSubgraph.MinimumKConnectedSubgraphInstance)).edgeSet = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v => fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by unfold WellFormed; decide, Graph _, le_rfl,
    by rw [hE, Set.ncard_singleton], fun S hS => ?_⟩
  obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
  have : Nonempty ((↑(∅ : Finset (Fin 2)) : Set (Fin 2))ᶜ : Set (Fin 2)) := ⟨⟨0, by simp⟩⟩
  refine ⟨fun u v => ?_⟩
  rcases u with ⟨u, -⟩
  rcases v with ⟨v, -⟩
  fin_cases u <;> fin_cases v
  · rfl
  · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  · rfl

/-- With `K = 2`, the path `0 - 1 - 2` is rejected: removing the middle vertex separates `0`
from `2`. -/
example :
    WellFormed (withK 2 ((3, [(0, 1), (1, 2)], 2) : MinimumKConnectedSubgraphFixedKInstance)) ∧
      minimumKConnectedSubgraphFixedKDec 2
        (bitEncode ((3, [(0, 1), (1, 2)], 2) : MinimumKConnectedSubgraphFixedKInstance)) =
          false := by
  have hf : ¬ MinimumKConnectedSubgraphFeasible
      (withK 2 ((3, [(0, 1), (1, 2)], 2) : MinimumKConnectedSubgraphFixedKInstance)) := by
    show ¬ MinimumKConnectedSubgraphFeasible (3, [(0, 1), (1, 2)], 2, 2)
    rintro ⟨H, hH, -, hc⟩
    obtain ⟨p⟩ := (hc {1} (by decide)).preconnected ⟨0, by simp⟩ ⟨2, by simp⟩
    obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {x | x.1 = 0} rfl (by simp)
    have hadj := hH d.adj
    have hs := d.snd.2
    simp only [Set.mem_ofPred_eq] at h1 h2
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hadj
    simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    have := d.snd.1.isLt
    rcases hadj with ⟨-, h | h⟩ <;> simp at h <;> omega
  exact ⟨by unfold WellFormed withK; decide,
    by simp [minimumKConnectedSubgraphFixedKDec, bitDecode_bitEncode, hf]⟩

/-- With `K = 3`, a graph on two vertices is malformed: `K` exceeds the number of vertices. -/
example :
    minimumKConnectedSubgraphFixedKDec 3
        (bitEncode ((2, [(0, 1)], 1) : MinimumKConnectedSubgraphFixedKInstance)) = false := by
  have hw : ¬ WellFormed (withK 3 ((2, [(0, 1)], 1) : MinimumKConnectedSubgraphFixedKInstance)) := by
    unfold WellFormed withK; decide
  simp [minimumKConnectedSubgraphFixedKDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumKConnectedSubgraphFixedKDec 1 [true] = false := by
  have h : bitDecode (α := MinimumKConnectedSubgraphFixedKInstance) [true] = none := rfl
  simp [minimumKConnectedSubgraphFixedKDec, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumKConnectedSubgraphFixedK
