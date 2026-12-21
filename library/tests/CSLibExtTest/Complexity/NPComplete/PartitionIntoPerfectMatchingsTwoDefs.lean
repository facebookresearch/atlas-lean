/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings
  (PartitionIntoPerfectMatchingsInstance Graph PartitionIntoPerfectMatchingsFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoPerfectMatchingsInstance) :
    partitionIntoPerfectMatchingsTwoDec (bitEncode i) = true ↔ WellFormed i ∧
        PartitionIntoPerfectMatchingsFeasible i := by
  simp [partitionIntoPerfectMatchingsTwoDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : PartitionIntoPerfectMatchingsInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A block in which every vertex has the listed partner as its only neighbour inside the block
induces a perfect matching. -/
private theorem isMatching_of_partner {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin k)
    (j : Fin k) (p : Fin n → Fin n) (h₁ : ∀ v, c v = j → c (p v) = j ∧ G.Adj v (p v))
    (h₂ : ∀ v y, c v = j → c y = j → G.Adj v y → y = p v) :
    ((⊤ : G.Subgraph).induce {v | c v = j}).IsMatching := by
  intro v hv
  simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hv
  refine ⟨p v, ?_, fun y hy => ?_⟩
  · simp only [SimpleGraph.Subgraph.induce_adj, Set.mem_ofPred_eq, SimpleGraph.Subgraph.top_adj]
    exact ⟨hv, (h₁ v hv).1, (h₁ v hv).2⟩
  · simp only [SimpleGraph.Subgraph.induce_adj, Set.mem_ofPred_eq,
      SimpleGraph.Subgraph.top_adj] at hy
    exact h₂ v y hv hy.2.1 hy.2.2

/-- In a block inducing a perfect matching, every vertex has a neighbour inside the block. -/
private theorem exists_partner {n k : ℕ} {G : SimpleGraph (Fin n)} {c : Fin n → Fin k} {j : Fin k}
    (h : ((⊤ : G.Subgraph).induce {v | c v = j}).IsMatching) (v : Fin n) (hv : c v = j) :
    ∃ w, c w = j ∧ G.Adj v w ∧ ∀ y, c y = j → G.Adj v y → y = w := by
  obtain ⟨w, hw, huniq⟩ := h (show v ∈ {v | c v = j} from hv)
  simp only [SimpleGraph.Subgraph.induce_adj, Set.mem_ofPred_eq,
    SimpleGraph.Subgraph.top_adj] at hw huniq
  exact ⟨w, hw.2.1, hw.2.2, fun y hy h' => huniq y ⟨hv, hy, h'⟩⟩

/-- The single edge is one block whose only vertices are partners. -/
private theorem edge_feasible (K : ℕ) (hK : 1 ≤ K) :
    PartitionIntoPerfectMatchingsFeasible ((2, [(0, 1)],
        K) : PartitionIntoPerfectMatchingsInstance) := by
  let : DecidableRel (Graph ((2, [(0, 1)], 0) : PartitionIntoPerfectMatchingsInstance)).Adj :=
      fun u v => decidable_of_iff _ (graph_adj ((2, [(0, 1)],
          0) : PartitionIntoPerfectMatchingsInstance) u v).symm
  have h₁ : ∀ v : Fin 2, (0 : Fin 1) = 0 →
      (0 : Fin 1) = 0 ∧ (Graph ((2, [(0, 1)],
          0) : PartitionIntoPerfectMatchingsInstance)).Adj v (1 - v) := by decide
  have h₂ : ∀ v y : Fin 2, (0 : Fin 1) = 0 → (0 : Fin 1) = 0 →
      (Graph ((2, [(0, 1)], 0) : PartitionIntoPerfectMatchingsInstance)).Adj v y → y = 1 - v :=
          by decide
  exact ⟨1, hK, fun _ => 0, fun j =>
    Subsingleton.elim 0 j ▸ isMatching_of_partner _ _ 0 (fun v => 1 - v) h₁ h₂⟩

/-- The single edge with `K = 2` is one perfect matching: the decision problem accepts. -/
example : partitionIntoPerfectMatchingsTwoDec (bitEncode ((2, [(0, 1)],
    2) : PartitionIntoPerfectMatchingsInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 2) : PartitionIntoPerfectMatchingsInstance) :=
    ⟨by unfold PartitionIntoPerfectMatchings.WellFormed; decide, rfl⟩
  simp [partitionIntoPerfectMatchingsTwoDec, bitDecode_bitEncode, hw, edge_feasible 2 (by decide)]

/-- Two isolated vertices have no partners: the decision problem rejects `K = 2`. -/
example : WellFormed ((2, [], 2) : PartitionIntoPerfectMatchingsInstance) ∧
    partitionIntoPerfectMatchingsTwoDec (bitEncode ((2, [],
        2) : PartitionIntoPerfectMatchingsInstance)) = false := by
  have hf : ¬ PartitionIntoPerfectMatchingsFeasible ((2, [],
      2) : PartitionIntoPerfectMatchingsInstance) := by
    rintro ⟨k, -, c, h⟩
    obtain ⟨w, -, hadj, -⟩ := exists_partner (h (c 0)) 0 rfl
    simp [graph_adj] at hadj
  exact ⟨⟨by unfold PartitionIntoPerfectMatchings.WellFormed; decide, rfl⟩,
    by simp [partitionIntoPerfectMatchingsTwoDec, bitDecode_bitEncode, hf]⟩

/-- The single edge is one perfect matching, but the bound must be `2`. -/
example : PartitionIntoPerfectMatchingsFeasible ((2, [(0, 1)],
    1) : PartitionIntoPerfectMatchingsInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 1) : PartitionIntoPerfectMatchingsInstance) :=
  ⟨edge_feasible 1 le_rfl, fun h => absurd h.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoPerfectMatchingsTwoDec [true] = false := by
  have h : bitDecode (α := PartitionIntoPerfectMatchingsInstance) [true] = none := rfl
  simp [partitionIntoPerfectMatchingsTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo
