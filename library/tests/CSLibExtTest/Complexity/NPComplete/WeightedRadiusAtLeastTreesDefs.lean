/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeightedRadiusAtLeastTreesDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.WeightedRadiusAtLeastTrees

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : WeightedRadiusInstance) :
    weightedRadiusAtLeastTreesDec (bitEncode i) = true ↔ WellFormed i ∧ WeightedRadiusFeasible i := by
  simp [weightedRadiusAtLeastTreesDec, bitDecode_bitEncode]

/-- The single edge `0 - 1` is a tree. -/
private theorem isTree_edge (K : ℕ) :
    (Graph ((2, [(0, 1)], [5], K) : WeightedRadiusInstance)).IsTree := by
  have hE : (Graph ((2, [(0, 1)], [5], K) : WeightedRadiusInstance)).edgeSet = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨⟨fun u v => ?_⟩, ?_⟩
  · fin_cases u <;> fin_cases v
    · rfl
    · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    · rfl
  · rw [Nat.card_coe_set_eq, hE, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `edgeLength` pairs the `j`-th listed edge with the `j`-th length, in either orientation, and
is `0` for a pair that is not listed. -/
example :
    edgeLength ((3, [(0, 1), (1, 2)], [4, 7], 9) : WeightedRadiusInstance) [4, 7] s(2, 1) = 7 ∧
      edgeLength ((3, [(0, 1), (1, 2)], [4, 7], 9) : WeightedRadiusInstance) [4, 7] s(0, 2) = 0 := by
  decide

/-- On the single edge of length `5`, each vertex has the other at distance `5`, meeting the
bound `5`. -/
example :
    weightedRadiusAtLeastTreesDec (bitEncode ((2, [(0, 1)], [5], 5) : WeightedRadiusInstance)) =
      true := by
  refine (dec_bitEncode _).2 ⟨⟨by decide, isTree_edge 5, rfl, by decide⟩, [5], List.Perm.refl _,
    fun v => ⟨if v = 0 then 1 else 0, fun p _ => ?_⟩⟩
  have huv : v ≠ (if v = 0 then 1 else 0) := by fin_cases v <;> decide
  have hne : p.edges ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [SimpleGraph.Walk.length_edges] at this
    exact huv (SimpleGraph.Walk.eq_of_length_eq_zero this)
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  have hw : edgeLength ((2, [(0, 1)], [5], 5) : WeightedRadiusInstance) [5] e = 5 := by
    have hadj := p.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ a b =>
      fin_cases a <;> fin_cases b <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph] <;>
        decide
  have := List.le_sum_of_mem (List.mem_map_of_mem
    (f := edgeLength ((2, [(0, 1)], [5], 5) : WeightedRadiusInstance) [5]) he)
  rw [hw] at this
  exact this

/-- On one vertex the only path, of length `0`, is below the bound `1`. -/
example :
    WellFormed ((1, [], [], 1) : WeightedRadiusInstance) ∧
      weightedRadiusAtLeastTreesDec (bitEncode ((1, [], [], 1) : WeightedRadiusInstance)) =
        false := by
  have hf : ¬ WeightedRadiusFeasible ((1, [], [], 1) : WeightedRadiusInstance) := by
    rintro ⟨w, -, h⟩
    obtain ⟨u, hu⟩ := h 0
    obtain rfl := Subsingleton.elim u 0
    have := hu .nil .nil
    simp [walkLength] at this
  exact ⟨⟨by decide, .of_subsingleton, rfl, by decide⟩,
    by simp [weightedRadiusAtLeastTreesDec, bitDecode_bitEncode, hf]⟩

/-- The bound `0` is malformed. -/
example : ¬ WellFormed ((1, [], [], 0) : WeightedRadiusInstance) :=
  fun h => absurd h.2.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : weightedRadiusAtLeastTreesDec [true] = false := by
  have h : bitDecode (α := WeightedRadiusInstance) [true] = none := rfl
  simp [weightedRadiusAtLeastTreesDec, h]

end MetaMathlibExt.Complexity.NPComplete.WeightedRadiusAtLeastTrees
