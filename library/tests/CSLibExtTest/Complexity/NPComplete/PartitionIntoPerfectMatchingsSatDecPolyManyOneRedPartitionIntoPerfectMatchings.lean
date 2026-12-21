/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsSatDecPolyManyOneRedPartitionIntoPerfectMatchings
import Mathlib.Tactic.FinCases

/-!
# Tests for the SAT reduction to PARTITION INTO PERFECT MATCHINGS

The examples check induced blocks, rejection of isolated vertices, and malformed encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings

open MetaMathlibExt.BitstringEncoding

private theorem edge_feasible : PartitionIntoPerfectMatchingsFeasible (2, [(0, 1)], 1) := by
  refine ⟨1, le_rfl, fun _ => 0, fun j v _ => ⟨v + 1, ?_, ?_⟩⟩
  · simp only [SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj]
    refine ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, ?_⟩
    fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · intro w hw
    have h := hw.adj_sub
    fin_cases v <;> fin_cases w <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

example : partitionIntoPerfectMatchingsDec
    (bitEncode ((2, [(0, 1)], 1) : PartitionIntoPerfectMatchingsInstance)) = true := by
  have hw : WellFormed (2, [(0, 1)], 1) := by unfold WellFormed; decide
  simp [partitionIntoPerfectMatchingsDec, hw, edge_feasible]

example : ¬ PartitionIntoPerfectMatchingsFeasible (1, [], 1) := by
  rintro ⟨k, _, c, hc⟩
  obtain ⟨w, hw, _⟩ := hc (c 0) (v := 0) rfl
  have h := hw.adj_sub
  rw [Fin.fin_one_eq_zero w] at h
  exact h.ne rfl

example : PartitionIntoPerfectMatchingsFeasible
    (4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2) := by
  refine ⟨2, le_rfl, fun v => if (v : ℕ) < 2 then 0 else 1, fun j v hv => ?_⟩
  simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hv
  subst hv
  refine ⟨if (v : ℕ) % 2 = 0 then v + 1 else v - 1, ?_, ?_⟩
  · simp only [SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj]
    fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · intro w hw
    have h := hw.adj_sub
    have h₂ := hw.snd_mem
    simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at h₂
    fin_cases v <;> fin_cases w <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

example : partitionIntoPerfectMatchingsDec [true] = false := rfl

private theorem triangle_with_leaves_feasible : PartitionIntoPerfectMatchingsFeasible
    (6, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)], 3) := by
  refine ⟨3, le_rfl, fun v => ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩,
    fun j v hv => ?_⟩
  simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hv
  subst hv
  refine ⟨if v.val < 3 then v + 3 else v - 3, ?_, fun w hw => ?_⟩
  · simp only [SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj]
    fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  · have ha := hw.adj_sub
    have hm := hw.snd_mem
    simp only [SimpleGraph.Subgraph.induce_verts, Set.mem_ofPred_eq] at hm
    fin_cases v <;> fin_cases w <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

example : partitionIntoPerfectMatchingsDec (bitEncode
    ((6, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)],
      3) : PartitionIntoPerfectMatchingsInstance)) = true := by
  have hw : WellFormed (6, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5)], 3) := by
    unfold WellFormed
    decide
  simp [partitionIntoPerfectMatchingsDec, hw, triangle_with_leaves_feasible]

example : partitionIntoPerfectMatchingsDec
    (bitEncode ((2, [(0, 1)], 3) : PartitionIntoPerfectMatchingsInstance)) = false := by
  have hw : ¬ WellFormed (2, [(0, 1)], 3) := by unfold WellFormed; decide
  simp [partitionIntoPerfectMatchingsDec, hw]

private theorem sat_encoded_true {φ : Cslib.CookLevin.CNF}
    (hφ : Cslib.CookLevin.CNFSat φ) :
    Cslib.CookLevin.satDec (Cslib.CookLevin.encodeCNF φ) = true := by
  classical
  have h : Cslib.CookLevin.encodeCNF φ ∈ Cslib.CookLevin.SATLang := ⟨φ, rfl, hφ⟩
  unfold Cslib.CookLevin.satDec
  simp only [h, ↓reduceIte]

private theorem sat_encoded_false {φ : Cslib.CookLevin.CNF}
    (hφ : ¬ Cslib.CookLevin.CNFSat φ) :
    Cslib.CookLevin.satDec (Cslib.CookLevin.encodeCNF φ) = false := by
  classical
  have h : Cslib.CookLevin.encodeCNF φ ∉ Cslib.CookLevin.SATLang := by
    rintro ⟨ψ, hψ, hs⟩
    have he := Cslib.CookLevin.encodeCNF_injective hψ
    subst ψ
    exact hφ hs
  unfold Cslib.CookLevin.satDec
  simp only [h, ↓reduceIte]

private theorem sat_empty_false : Cslib.CookLevin.satDec [] = false := by
  classical
  have h : [] ∉ Cslib.CookLevin.SATLang := by
    rintro ⟨φ, hφ, _⟩
    have hd := congrArg Cslib.CookLevin.decodeCNF hφ
    have hn : Cslib.CookLevin.decodeCNF [] = none := rfl
    rw [Cslib.CookLevin.decodeCNF_encodeCNF, hn] at hd
    cases hd
  unfold Cslib.CookLevin.satDec
  simp only [h, ↓reduceIte]

/-- One polynomial-time map preserves a satisfiable formula, an inconsistent formula,
and an undecodable input. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    partitionIntoPerfectMatchingsDec
      (f (Cslib.CookLevin.encodeCNF [[(0, true), (1, false)], [(1, false)]])) = true ∧
    partitionIntoPerfectMatchingsDec
      (f (Cslib.CookLevin.encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    partitionIntoPerfectMatchingsDec (f []) = false := by
  have hyes : Cslib.CookLevin.CNFSat [[(0, true), (1, false)], [(1, false)]] := by
    refine ⟨fun x => x == 0, fun C hC => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl
    · exact ⟨0, true, by simp, by decide⟩
    · exact ⟨1, false, by simp, by decide⟩
  have hno : ¬ Cslib.CookLevin.CNFSat [[(0, true)], [(0, false)]] := by
    rintro ⟨v, hv⟩
    have ht : v 0 = true := by simpa using hv [(0, true)] (by simp)
    have hf : v 0 = false := by simpa using hv [(0, false)] (by simp)
    rw [ht] at hf
    cases hf
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_partitionIntoPerfectMatchings
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h]
    exact sat_encoded_true hyes
  · rw [← h]
    exact sat_encoded_false hno
  · rw [← h]
    exact sat_empty_false

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchings
