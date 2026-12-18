/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetBipartiteHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to DOMINATING SET on bipartite graphs

Exercises `satDec_polyManyOneRed_dominatingSetBipartite` on satisfiable, unsatisfiable, empty,
empty-clause, and malformed SAT inputs, together with bipartite and non-bipartite graph boundary
cases of `dominatingSetBipartiteDec`.
-/

namespace CSLibExtTest.Complexity.NPComplete.DominatingSetBipartiteHardness

open MetaMathlibExt.Complexity.NPComplete.DominatingSet
  (DominatingSetInstance DominatingSetFeasible Graph)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetBipartite
open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin Cslib.Logic.LegacyPL
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

private def satFormula : CNF := [[(0, true), (1, false)], [(0, false), (1, true)]]

private def unsatFormula : CNF := [[(0, true)], [(0, false)]]

private theorem satFormula_satisfiable : CNFSat satFormula := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, true, by simp, rfl⟩
  · exact ⟨1, true, by simp, rfl⟩

private theorem unsatFormula_unsatisfiable : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  have ht := hv [(0, true)] (by simp [unsatFormula])
  have hf := hv [(0, false)] (by simp [unsatFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
  obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
  simp_all

private theorem emptyFormula_satisfiable : CNFSat ([] : CNF) :=
  ⟨fun _ => false, fun _ hc => by cases hc⟩

private theorem emptyClause_unsatisfiable : ¬ CNFSat ([[]] : CNF) := by
  rintro ⟨v, hv⟩
  obtain ⟨_, _, hc, _⟩ := hv [] (by simp)
  cases hc

/-- The reduction distinguishes satisfiable, empty, unsatisfiable, empty-clause, and malformed SAT
inputs. -/
private theorem reduction_preserves_cases :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      dominatingSetBipartiteDec (f (encodeCNF satFormula)) = true ∧
      dominatingSetBipartiteDec (f (encodeCNF ([] : CNF))) = true ∧
      dominatingSetBipartiteDec (f (encodeCNF unsatFormula)) = false ∧
      dominatingSetBipartiteDec (f (encodeCNF ([[]] : CNF))) = false ∧
      dominatingSetBipartiteDec (f []) = false ∧
      dominatingSetBipartiteDec (f [true]) = false := by
  obtain ⟨f, hf, hcorr⟩ := satDec_polyManyOneRed_dominatingSetBipartite
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcorr]; exact (satDec_encodeCNF satFormula).mpr satFormula_satisfiable
  · rw [← hcorr]; exact (satDec_encodeCNF []).mpr emptyFormula_satisfiable
  · rw [← hcorr]
    exact Bool.eq_false_iff.mpr fun h =>
      unsatFormula_unsatisfiable ((satDec_encodeCNF unsatFormula).mp h)
  · rw [← hcorr]
    exact Bool.eq_false_iff.mpr fun h =>
      emptyClause_unsatisfiable ((satDec_encodeCNF [[]]).mp h)
  · rw [← hcorr]; exact satDec_of_decodeCNF_eq_none rfl
  · rw [← hcorr]; exact satDec_of_decodeCNF_eq_none rfl

/-- The empty graph with bound `K = 1` is well formed, bipartite, and feasible. -/
example : dominatingSetBipartiteDec
    (bitEncode ((0, [], 1) : DominatingSetInstance)) = true := by
  classical
  have hwf : WellFormed ((0, [], 1) : DominatingSetInstance) :=
    ⟨⟨by decide, fun _ h => by cases h⟩,
      ⟨SimpleGraph.Coloring.mk (fun v => Fin.elim0 v) fun {a} => Fin.elim0 a⟩, by decide⟩
  have hfeas : DominatingSetFeasible ((0, [], 1) : DominatingSetInstance) :=
    ⟨∅, by simp, fun v => Fin.elim0 v⟩
  simp [dominatingSetBipartiteDec, hwf, hfeas]

/-- A triangle `K₃` is not bipartite and is rejected even with `K = 1`. -/
example : dominatingSetBipartiteDec
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 1) : DominatingSetInstance)) = false := by
  classical
  have hnotBip : ¬ (Graph ((3, [(0, 1), (1, 2), (0, 2)], 1) :
      DominatingSetInstance)).IsBipartite := by
    rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    have h12 : c 1 ≠ c 2 := c.valid (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    have h02 : c 0 ≠ c 2 := c.valid (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    omega
  simp [dominatingSetBipartiteDec, WellFormed, hnotBip]

/-- The path `P₄` is bipartite and has domination number 2: rejected at `K = 1`, accepted at
`K = 2`. -/
private def p4Edges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3)]

private theorem p4_isBipartite (K : ℕ) :
    (Graph ((4, p4Edges, K) : DominatingSetInstance)).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v : Fin 4 => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro a b hab
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    p4Edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
  rcases hab.2 with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    intro h <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> omega

example : dominatingSetBipartiteDec
    (bitEncode ((4, p4Edges, 1) : DominatingSetInstance)) = false := by
  classical
  have hinfeas : ¬ DominatingSetFeasible ((4, p4Edges, 1) : DominatingSetInstance) := by
    rintro ⟨S, hScard, hdom⟩
    have h1 : S.card ≤ 1 := hScard
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨x, hx⟩
    · rcases hdom 0 with h | ⟨u, hu, _⟩
      · simp at h
      · simp at hu
    · have hS : S = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => by
        by_contra hne
        have h2 : ({x, y} : Finset (Fin 4)).card ≤ S.card :=
          Finset.card_le_card (by simp [Finset.insert_subset_iff, hx, hy])
        rw [Finset.card_pair (Ne.symm hne)] at h2
        omega⟩
      subst hS
      have h0 := hdom 0
      have h3 := hdom 3
      fin_cases x <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph, p4Edges] at h0 h3
  simp [dominatingSetBipartiteDec, hinfeas]

example : dominatingSetBipartiteDec
    (bitEncode ((4, p4Edges, 2) : DominatingSetInstance)) = true := by
  classical
  have hwf : WellFormed ((4, p4Edges, 2) : DominatingSetInstance) :=
    ⟨⟨by decide, by decide⟩, p4_isBipartite 2, by decide⟩
  have hfeas : DominatingSetFeasible ((4, p4Edges, 2) : DominatingSetInstance) := by
    refine ⟨{1, 2}, by decide, fun v => ?_⟩
    fin_cases v
    · right; exact ⟨1, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, p4Edges]⟩
    · left; simp
    · left; simp
    · right; exact ⟨2, by simp, by simp [Graph, Cslib.Complexity.Karp.edgeGraph, p4Edges]⟩
  simp [dominatingSetBipartiteDec, hwf, hfeas]

end CSLibExtTest.Complexity.NPComplete.DominatingSetBipartiteHardness
