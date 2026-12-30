/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularHardness
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to feedback vertex set on regular Hamiltonian graphs

The decision language checks Hamiltonicity as part of acceptance. Keep the regular
Hamiltonian circuit instance and set the deletion budget to the number of vertices.
Deleting every vertex leaves a forest. A graph without a Hamiltonian cycle is rejected
regardless of the budget, so this is not a reduction to a promise problem.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetRegularHamiltonian

open FeedbackVertexSet (FeedbackVertexSetInstance Graph FeedbackVertexSetFeasible)

open Classical in
/-- Well-formedness of an instance for a fixed `k`: a well-formed FEEDBACK VERTEX SET instance
(a simple edge list on `Fin n`) whose graph is `k`-regular and has a Hamiltonian cycle. -/
def WellFormed (k : ℕ) (i : FeedbackVertexSetInstance) : Prop :=
  FeedbackVertexSet.WellFormed i ∧ (Graph i).IsRegularOfDegree k ∧
    ∃ (a : Fin i.1) (p : (Graph i).Walk a a), p.IsHamiltonianCycle

open Classical in
/-- FEEDBACK VERTEX SET on `k`-regular Hamiltonian graphs as a decision problem over
bitstrings. -/
noncomputable def feedbackVertexSetRegularHamiltonianDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := FeedbackVertexSetInstance) x with
  | some i => decide (WellFormed k i ∧ FeedbackVertexSetFeasible i)
  | none => false

open HamiltonianCircuitRegular
  (hamiltonianCircuitRegularDec satDec_polyManyOneRed_hamiltonianCircuitRegular)
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance)
open Cslib.Complexity.PolyTimeKit
open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private def send (i : HamiltonianCycleUndirectedInstance) : FeedbackVertexSetInstance :=
  (i.1, i.2, i.1)

private theorem accept_iff (k n : ℕ) (E : List (ℕ × ℕ)) :
    (HamiltonianCircuitRegular.WellFormed k (n, E) ∧
      HamiltonianCycleUndirected.HamiltonianCycleUndirectedFeasible (n, E)) ↔
    WellFormed k (n, E, n) ∧ FeedbackVertexSetFeasible (n, E, n) := by
  constructor
  · rintro ⟨⟨⟨_, he⟩, hr⟩, hn, hc⟩
    change 3 ≤ n at hn
    refine ⟨⟨he, hr, hc (by rw [Fintype.card_fin]; change n ≠ 1; omega)⟩,
      Finset.univ, by simp, ?_⟩
    intro v
    exact (Finset.mem_compl.mp v.property (Finset.mem_univ _)).elim
  · rintro ⟨⟨hw, hr, a, p, hp⟩, _⟩
    have hn : 3 ≤ n := by
      simpa using (SimpleGraph.Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card.mp hp).2
    exact ⟨⟨⟨by change 0 < n; omega, hw⟩, hr⟩, hn, hp.isHamiltonian⟩

/-- **SAT reduces to FEEDBACK VERTEX SET on `k`-regular Hamiltonian graphs for every fixed `k ≥
4`.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Cavallaro (2019) (unrefereed bachelor thesis), Theorem
3.29. -/
public theorem satDec_polyManyOneRed_feedbackVertexSetRegularHamiltonian (k : ℕ)
    (_hk : 4 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (feedbackVertexSetRegularHamiltonianDec k) := by
  classical
  apply (satDec_polyManyOneRed_hamiltonianCircuitRegular k _hk).trans
  have hi := Cslib.Complexity.isPolyTime_id (α := HamiltonianCycleUndirectedInstance)
  have hs : IsPolyTime send := polyProd (polyFst hi) (polyProd (polySnd hi) (polyFst hi))
  refine ⟨_, polyDecodeThen (hs.comp polyEncode)
    (bitEncode ((0, [], 0) : FeedbackVertexSetInstance)), fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianCycleUndirectedInstance) x with
  | none =>
    simp [hamiltonianCircuitRegularDec, feedbackVertexSetRegularHamiltonianDec, hx, WellFormed]
  | some i =>
    obtain ⟨n, E⟩ := i
    simp only [hamiltonianCircuitRegularDec, feedbackVertexSetRegularHamiltonianDec, hx,
      Option.elim_some, Function.comp_apply, send, bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact accept_iff k n E

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetRegularHamiltonian
