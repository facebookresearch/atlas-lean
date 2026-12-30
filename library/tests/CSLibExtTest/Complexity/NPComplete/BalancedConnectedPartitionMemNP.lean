/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BalancedConnectedPartitionMemNP
import Mathlib.Algebra.BigOperators.Fin

/-!
# BALANCED CONNECTED PARTITION NP membership tests

The tests decide the edge `0 - 1` with weights `1, 1`: with the bound `1` it is a yes-instance,
split into its two vertices; with the bound `2` it is a no-instance, since the two halves of a
partition weigh `2` together. An instance with the bound `0` and an instance with too few weights
are malformed, and a bit string that does not decode as an instance is rejected. Through the
verifier that NP membership provides, some short certificate of the yes-instance is accepted, and
every short certificate of the no-instance and of the two malformed instances is rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.BalancedConnectedPartitionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BalancedConnectedPartition

-- The edge `0 - 1` with weights `1, 1` and the bound `1`.
private abbrev edge : BalancedConnectedPartitionInstance := (2, [(0, 1)], [1, 1], 1)

-- The edge with the bound `2`.
private abbrev heavy : BalancedConnectedPartitionInstance := (2, [(0, 1)], [1, 1], 2)

-- The edge with the bound `0`, which well-formedness excludes.
private abbrev zeroBound : BalancedConnectedPartitionInstance := (2, [(0, 1)], [1, 1], 0)

-- Two vertices but a single weight.
private abbrev oneWeight : BalancedConnectedPartitionInstance := (2, [(0, 1)], [1], 1)

-- The graph of the edge is connected.
private theorem edge_connected : (Graph edge).Connected := by
  have h₀₁ : (Graph edge).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h : ∀ v : Fin 2, (Graph edge).Reachable 0 v := by
    intro v
    fin_cases v
    · rfl
    · exact h₀₁.reachable
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (h u).symm.trans (h v), ⟨0⟩⟩

-- A single vertex induces a connected subgraph.
private theorem singleton_connected (G : SimpleGraph (Fin 2)) (v : Fin 2) :
    (G.induce (({v} : Finset (Fin 2)) : Set (Fin 2))).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun a b => ?_, ⟨⟨v, by simp⟩⟩⟩
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
  subst ha
  subst hb
  rfl

private theorem edge_accepted : balancedConnectedPartitionDec (bitEncode edge) = true := by
  simp only [balancedConnectedPartitionDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hcompl : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  refine ⟨⟨by decide, edge_connected, rfl, by decide⟩, {0}, by simp, by simp [hcompl],
    singleton_connected _ 0, ?_, ?_⟩
  · rw [hcompl]
    exact singleton_connected _ 1
  · rw [hcompl]
    simp [weight]

private theorem heavy_rejected : balancedConnectedPartitionDec (bitEncode heavy) = false := by
  simp only [balancedConnectedPartitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, -, -, -, -, hS⟩
  have htot : ∑ v ∈ S, weight heavy v + ∑ v ∈ Sᶜ, weight heavy v = 2 := by
    rw [Finset.sum_add_sum_compl]
    simp [weight, Fin.sum_univ_two]
  rw [le_min_iff] at hS
  change 2 ≤ _ ∧ 2 ≤ _ at hS
  omega

-- The bound `0` makes the instance malformed.
example : balancedConnectedPartitionDec (bitEncode zeroBound) = false := by
  simp [balancedConnectedPartitionDec, bitDecode_bitEncode, WellFormed]

-- Too few weights make the instance malformed.
example : balancedConnectedPartitionDec (bitEncode oneWeight) = false := by
  simp [balancedConnectedPartitionDec, bitDecode_bitEncode, WellFormed]

-- A bit string that does not decode as an instance is rejected.
example : balancedConnectedPartitionDec [true] = false := rfl

-- The verifier that NP membership provides accepts some short certificate of the yes-instance and
-- rejects every short certificate of the no-instance and of the malformed instances.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode edge).length ∧ R (bitEncode edge, w) = true) ∧
    ∀ i ∈ [heavy, zeroBound, oneWeight], ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode i).length → R (bitEncode i, w) = false := by
  obtain ⟨p, R, hR, h⟩ := balancedConnectedPartition_mem_NP
  refine ⟨p, R, hR, (h _).mp edge_accepted, fun i hi w hw => ?_⟩
  have hrej : balancedConnectedPartitionDec (bitEncode i) = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact heavy_rejected
    · simp [balancedConnectedPartitionDec, bitDecode_bitEncode, WellFormed]
    · simp [balancedConnectedPartitionDec, bitDecode_bitEncode, WellFormed]
  cases hr : R (bitEncode i, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [hrej] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.BalancedConnectedPartitionMemNP
