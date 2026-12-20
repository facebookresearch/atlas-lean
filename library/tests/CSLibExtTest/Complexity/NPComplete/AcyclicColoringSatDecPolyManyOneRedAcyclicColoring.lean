/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AcyclicColoringSatDecPolyManyOneRedAcyclicColoring

/-!
# Tests for the SAT reduction to ACYCLIC COLORING

Checks an accepted triangle with three colors, a triangle rejected for lack of a proper
2-coloring, a 4-cycle that is properly 2-colorable but has no acyclic 2-coloring, malformed
instances (no colors, a loop) and an undecodable input. A corollary of the reduction
distinguishes satisfiable and unsatisfiable CNF encodings and malformed SAT input.

Source:
T. F. Coleman and J.-Y. Cai, "The cyclic coloring problem and estimation of sparse Hessian
matrices", SIAM Journal on Algebraic and Discrete Methods 7(2) (1986), 221-235,
doi:10.1137/0607026, Theorem 3.1.
-/

namespace CSLibExtTest.Complexity.NPComplete.AcyclicColoringSatDecPolyManyOneRedAcyclicColoring

open MetaMathlibExt.Complexity.NPComplete.AcyclicColoring
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open MathlibExt.GraphTheory.AcyclicChromaticMaxDegreeErdosProblem797Wanted (IsAcyclicColoring)
open MetaMathlibExt.BitstringEncoding Cslib.CookLevin

private abbrev triangle (k : ℕ) : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], k)

private theorem triangle_wellFormed (k : ℕ) (hk : 0 < k) : WellFormed (triangle k) := by
  refine ⟨?_, hk⟩
  simp [MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed]

private theorem pair_acyclic (G : SimpleGraph (Fin 3)) (i j : Fin 3) :
    (G.induce {v : Fin 3 | v = i ∨ v = j}).IsAcyclic := by
  have hs : {v : Fin 3 | v = i ∨ v = j} = ({i, j} : Set (Fin 3)) := by
    ext v
    simp
  apply SimpleGraph.IsAcyclic.of_card_le_two
  change Set.encard {v : Fin 3 | v = i ∨ v = j} ≤ 2
  rw [hs]
  refine (Set.encard_insert_le _ _).trans ?_
  rw [Set.encard_singleton]
  exact le_of_eq one_add_one_eq_two

private theorem triangle_feasible : AcyclicColoringFeasible (triangle 3) :=
  ⟨fun v => v, fun _ _ h => (Graph (triangle 3)).ne_of_adj h, fun i j => pair_acyclic _ i j⟩

private theorem triangle_accepted : acyclicColoringDec (bitEncode (triangle 3)) = true := by
  classical
  simp [acyclicColoringDec, triangle_wellFormed 3 (by decide), triangle_feasible]

private theorem triangle_infeasible : ¬ AcyclicColoringFeasible (triangle 2) := by
  rintro ⟨f, hf, -⟩
  have key : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a ≠ c → False := by decide
  have h01 : (Graph (triangle 2)).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph (triangle 2)).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h02 : (Graph (triangle 2)).Adj 0 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  exact key (f 0) (f 1) (f 2) (hf _ _ h01) (hf _ _ h12) (hf _ _ h02)

private theorem triangle_rejected : acyclicColoringDec (bitEncode (triangle 2)) = false := by
  classical
  simp [acyclicColoringDec, triangle_infeasible]

private abbrev square : GraphColoringInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2)

private theorem square_adj01 : (Graph square).Adj 0 1 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, square]

private theorem square_adj12 : (Graph square).Adj 1 2 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, square]

private theorem square_adj23 : (Graph square).Adj 2 3 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, square]

private theorem square_adj03 : (Graph square).Adj 0 3 := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, square]

/-- The 4-cycle is properly 2-colorable, so only the forest condition rejects it. -/
private theorem square_colorable : (Graph square).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v h e
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  have := congrArg Fin.val e
  simp only at this
  omega

private theorem square_infeasible : ¬ AcyclicColoringFeasible square := by
  rintro ⟨f, hp, hf⟩
  have key : ∀ a b c d : Fin 2, a ≠ b → b ≠ c → c ≠ d → a ≠ d → a = c ∧ b = d := by decide
  obtain ⟨h02, h13⟩ := key (f 0) (f 1) (f 2) (f 3) (hp _ _ square_adj01) (hp _ _ square_adj12)
    (hp _ _ square_adj23) (hp _ _ square_adj03)
  let S : Set (Fin 4) := {v | f v = f 0 ∨ f v = f 1}
  let a : S := ⟨0, Or.inl rfl⟩
  let b : S := ⟨2, Or.inl h02.symm⟩
  let p : S := ⟨1, Or.inr rfl⟩
  let q : S := ⟨3, Or.inr h13.symm⟩
  have hap : ((Graph square).induce S).Adj a p := square_adj01
  have hpb : ((Graph square).induce S).Adj p b := square_adj12
  have haq : ((Graph square).induce S).Adj a q := square_adj03
  have hqb : ((Graph square).induce S).Adj q b := square_adj23.symm
  have h1 : (SimpleGraph.Walk.cons hap (SimpleGraph.Walk.cons hpb .nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff, a, b, p]
  have h2 : (SimpleGraph.Walk.cons haq (SimpleGraph.Walk.cons hqb .nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff, a, b, q]
  have h := congrArg (fun r : ((Graph square).induce S).Path a b => r.1.getVert 1)
    (((hf (f 0) (f 1)).subsingleton_path a b).elim ⟨_, h1⟩ ⟨_, h2⟩)
  simp [p, q] at h

private theorem square_rejected : acyclicColoringDec (bitEncode square) = false := by
  classical
  simp [acyclicColoringDec, square_infeasible]

private theorem no_colors_rejected :
    acyclicColoringDec (bitEncode ((1, [], 0) : GraphColoringInstance)) = false := by
  classical
  simp [acyclicColoringDec, WellFormed]

private theorem loop_rejected :
    acyclicColoringDec (bitEncode ((2, [(0, 0)], 3) : GraphColoringInstance)) = false := by
  classical
  simp [acyclicColoringDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed]

private theorem undecodable_rejected : acyclicColoringDec [] = false := rfl

private def satFormula : CNF := [[(3, true), (4, false)], [(3, false), (4, true)]]

private def unsatFormula : CNF := [[(3, true)], [(3, false)]]

private theorem satFormula_satisfiable : CNFSat satFormula := by
  refine ⟨fun _ => true, ?_⟩
  intro c hc
  simp only [satFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨3, true, by simp, rfl⟩
  · exact ⟨4, true, by simp, rfl⟩

private theorem unsatFormula_unsatisfiable : ¬ CNFSat unsatFormula := by
  rintro ⟨v, hv⟩
  have ht := hv [(3, true)] (by simp [unsatFormula])
  have hf := hv [(3, false)] (by simp [unsatFormula])
  simp only [List.mem_singleton, Prod.mk.injEq] at ht hf
  obtain ⟨_, _, ⟨rfl, rfl⟩, ht⟩ := ht
  obtain ⟨_, _, ⟨rfl, rfl⟩, hf⟩ := hf
  simp_all

private theorem sat_encoded_accepted : satDec (encodeCNF satFormula) = true := by
  classical
  have hx : encodeCNF satFormula ∈ SATLang := ⟨satFormula, rfl, satFormula_satisfiable⟩
  simp only [satDec, ite_eq_left hx]

private theorem unsat_encoded_rejected : satDec (encodeCNF unsatFormula) = false := by
  classical
  have hnot : ¬ IsSATEncoded (encodeCNF unsatFormula) := by
    rintro ⟨φ, he, hφ⟩
    exact unsatFormula_unsatisfiable (encodeCNF_injective he ▸ hφ)
  simp [satDec, SATLang, hnot]

private theorem sat_undecodable_rejected : satDec [] = false := by
  classical
  have hnot : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he, _⟩
    have hd := decodeCNF_encodeCNF φ
    rw [he] at hd
    simp [decodeCNF, decodeCNFAux, readUnaryLength] at hd
  simp [satDec, SATLang, hnot]

private theorem reduction_distinguishes_inputs :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      acyclicColoringDec (f (encodeCNF satFormula)) = true ∧
      acyclicColoringDec (f (encodeCNF unsatFormula)) = false ∧
      acyclicColoringDec (f []) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_acyclicColoring
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    exact sat_encoded_accepted
  · rw [← hcorrect]
    exact unsat_encoded_rejected
  · rw [← hcorrect]
    exact sat_undecodable_rejected

end CSLibExtTest.Complexity.NPComplete.AcyclicColoringSatDecPolyManyOneRedAcyclicColoring
