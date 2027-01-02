/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPlanarDefs
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetForestCertificate
import
  CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegularHamiltonianCircuitPlanarRegularMemNP

/-!
# Feedback vertex sets on planar 4-regular Hamiltonian graphs

The graph verifier checks planarity, degree four and Hamiltonicity on the same edge list
as the forest verifier. The positive budget ensures there is a vertex, so regularity
implies the order bound required by the Hamiltonian circuit problem.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanarFourRegularHamiltonian

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
  (FeedbackVertexSetInstance Graph FeedbackVertexSetFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode)

open Classical in
/-- Well-formedness of an instance: a well-formed instance of FEEDBACK VERTEX SET on planar
graphs (a simple edge list on `Fin n`, a planar graph, `0 < K ≤ n`) whose graph is 4-regular
and Hamiltonian. -/
def WellFormed (i : FeedbackVertexSetInstance) : Prop :=
  FeedbackVertexSetPlanar.WellFormed i ∧ (Graph i).IsRegularOfDegree 4 ∧ (Graph i).IsHamiltonian

open Classical in
/-- FEEDBACK VERTEX SET on planar 4-regular Hamiltonian graphs as a decision problem over
bitstrings. -/
noncomputable def feedbackVertexSetPlanarFourRegularHamiltonianDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := FeedbackVertexSetInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackVertexSetFeasible i)
  | none => false

/-- **FEEDBACK VERTEX SET on planar 4-regular Hamiltonian graphs belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetPlanarFourRegularHamiltonian_mem_NP :
    feedbackVertexSetPlanarFourRegularHamiltonianDec ∈ Cslib.Complexity.NP := by
  classical
  apply FeedbackVertexSet.mem_NP_of_graph_restriction
    (HamiltonianCircuitPlanarRegular.hamiltonianCircuitPlanarRegular_mem_NP 4 (.inl rfl))
  intro x
  cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
  | none => simp [feedbackVertexSetPlanarFourRegularHamiltonianDec, hx]
  | some i =>
    simp only [feedbackVertexSetPlanarFourRegularHamiltonianDec, hx, decide_eq_true_eq,
      Option.some.injEq, exists_eq_left',
      HamiltonianCircuitPlanarRegular.hamiltonianCircuitPlanarRegularDec, bitDecode_bitEncode]
    constructor
    · rintro ⟨⟨⟨hw, hp, hk, hkn⟩, hr, hh⟩, hf⟩
      have hn := hk.trans_le hkn
      have hc := (Graph i).degree_lt_card_verts ⟨0, hn⟩
      rw [hr _, Fintype.card_fin] at hc
      exact ⟨hk, hkn, hw, hf, ⟨⟨hn, hw⟩, hp, hr⟩, by change 3 ≤ i.1; omega, hh⟩
    · rintro ⟨hk, hkn, hw, hf, ⟨-, hp, hr⟩, -, hh⟩
      exact ⟨⟨⟨hw, hp, hk, hkn⟩, hr, hh⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanarFourRegularHamiltonian
