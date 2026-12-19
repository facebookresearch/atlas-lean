/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ColoringK15TriangleFreeSatDecPolyManyOneRedColoringK15TriangleFree
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Tests for the SAT reduction to K-colorability of `(K_{1,5}, triangle)`-free graphs

Checks the decision problem on an accepted instance, an instance with zero colors, a triangle,
and an undecodable input. A corollary of the reduction distinguishes satisfiable and
unsatisfiable CNF encodings and malformed SAT input.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY;
F. Maffray and M. Preissmann, "On the NP-completeness of the k-colorability problem for
triangle-free graphs", Discrete Mathematics 162 (1996), 313-317,
doi:10.1016/S0012-365X(97)89267-9.
-/

namespace CSLibExtTest.Complexity.NPComplete.ColoringK15TriangleFreeSatDecPolyManyOneRedColoringK15TriangleFree

open MetaMathlibExt.Complexity.NPComplete.ColoringK15TriangleFree
open MetaMathlibExt.Complexity.NPComplete.GraphColoring
  (GraphColoringInstance Graph GraphColoringFeasible)
open MetaMathlibExt.BitstringEncoding
open Cslib.CookLevin

/-- The reduction is available as a polynomial-time many-one reduction. -/
example : Cslib.Complexity.PolyManyOneRed satDec coloringK15TriangleFreeDec :=
  satDec_polyManyOneRed_coloringK15TriangleFree

/-- A single edge with three colors. -/
private abbrev edge : GraphColoringInstance := (2, [(0, 1)], 3)

/-- A single edge is triangle-free, has no five-leaf star and is 3-colorable. -/
example : coloringK15TriangleFreeDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by
    refine ⟨by unfold MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed; decide, by decide,
      SimpleGraph.cliqueFree_of_card_lt (by simp), ?_⟩
    rintro ⟨f⟩
    have := Fintype.card_le_of_injective f f.injective
    simp at this
  have hf : GraphColoringFeasible edge :=
    ((Graph edge).colorable_of_fintype).mono (by simp)
  simp [coloringK15TriangleFreeDec, hw, hf]

/-- The number of colors must be positive. -/
example : coloringK15TriangleFreeDec
    (bitEncode ((2, [(0, 1)], 0) : GraphColoringInstance)) = false := by
  simp [coloringK15TriangleFreeDec, WellFormed]

/-- A triangle is rejected even with enough colors. -/
example : coloringK15TriangleFreeDec
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 3) : GraphColoringInstance)) = false := by
  have h : ¬ (Graph ((3, [(0, 1), (1, 2), (0, 2)], 3) : GraphColoringInstance)).CliqueFree 3 := by
    intro hc
    apply hc {0, 1, 2}
    refine ⟨?_, by decide⟩
    simp [SimpleGraph.isClique_iff, Set.Pairwise, Graph, Cslib.Complexity.Karp.edgeGraph]
  simp [coloringK15TriangleFreeDec, WellFormed, h]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : coloringK15TriangleFreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [coloringK15TriangleFreeDec, h]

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

/-- The reduction sends a satisfiable formula to an accepted graph, and an unsatisfiable formula
and an undecodable input to rejected ones. -/
example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      coloringK15TriangleFreeDec (f (encodeCNF satFormula)) = true ∧
      coloringK15TriangleFreeDec (f (encodeCNF unsatFormula)) = false ∧
      coloringK15TriangleFreeDec (f []) = false := by
  obtain ⟨f, hf, hcorrect⟩ := satDec_polyManyOneRed_coloringK15TriangleFree
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hcorrect]
    exact sat_encoded_accepted
  · rw [← hcorrect]
    exact unsat_encoded_rejected
  · rw [← hcorrect]
    exact sat_undecodable_rejected

/-- Every problem reducing to SAT reduces to the restricted coloring problem. -/
example {L : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (h : Cslib.Complexity.PolyManyOneRed L satDec) :
    Cslib.Complexity.PolyManyOneRed L coloringK15TriangleFreeDec := by
  obtain ⟨g, hg, hgc⟩ := h
  obtain ⟨f, hf, hfc⟩ := satDec_polyManyOneRed_coloringK15TriangleFree
  exact ⟨f ∘ g, MetaMathlibExt.ComplexityTheory.IsPolyTime.comp hg hf,
    fun x => (hgc x).trans (hfc (g x))⟩

end CSLibExtTest.Complexity.NPComplete.ColoringK15TriangleFreeSatDecPolyManyOneRedColoringK15TriangleFree
