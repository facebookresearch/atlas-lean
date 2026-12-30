/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetTwoSubdivision
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolyTimeKit.NatBasic
import CSLibExt.Computability.Complexity.Preimage

/-!
# Forest certificates with a graph restriction

Check the positive deletion budget and the sparse forest certificate on the input string.
A second verifier receives the encoded vertex count and edge list without the budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity (and_mem_NP isPolyTime_const isPolyTime_id)
open Cslib.Complexity.PolyTimeKit
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private def budget (i : FeedbackVertexSetInstance) : Bool :=
  decide (0 < i.2.2) && decide (i.2.2 ≤ i.1)

open Classical in
private noncomputable def boundedForest : DecisionProblem := fun x =>
  (bitDecode (α := FeedbackVertexSetInstance) x).elim false fun i =>
    budget i && decide (WellFormed i ∧ FeedbackVertexSetFeasible i)

private theorem boundedForest_mem_NP : boundedForest ∈ NP := by
  classical
  obtain ⟨V, hV, hs⟩ := FeedbackVertexSetTwoSubdivision.exists_forest_verifier
  let check := fun x : List Bool => (bitDecode x).elim false budget
  have hi := isPolyTime_id (α := FeedbackVertexSetInstance)
  have hk := polySnd (polySnd hi)
  have ht : IsPolyTime check := polyDecodeThen (f := budget)
    (polyAnd (polyLtNat (isPolyTime_const 0) hk) (polyLeNat hk (polyFst hi))) false
  refine ⟨Polynomial.C 72 * (Polynomial.X + 1) ^ 2, fun p => check p.1 && V p,
    polyAnd ((polyFst isPolyTime_id).comp ht) hV, fun x => ?_⟩
  cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
  | none => simp [boundedForest, check, hx]
  | some i =>
    simp only [boundedForest, check, hx, Option.elim_some, Bool.and_eq_true, decide_eq_true_eq,
      hs x i hx, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    exact ⟨fun ⟨h, w, hw, hv⟩ => ⟨w, hw, h, hv⟩, fun ⟨w, hw, h, hv⟩ => ⟨h, w, hw, hv⟩⟩

/-- Let `P` be a decision problem in NP. If `L` accepts exactly the strings decoding to a
triple `(n, es, K)` with `0 < K ≤ n`, a simple edge list `es` on `Fin n`, a feedback vertex
set of size at most `K`, and `P` accepting the encoding of `(n, es)`, then `L` is in NP. -/
public theorem mem_NP_of_graph_restriction {L P : DecisionProblem} (hp : P ∈ NP)
    (spec : ∀ x, L x = true ↔ ∃ i : FeedbackVertexSetInstance, bitDecode x = some i ∧
      0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ WellFormed i ∧ FeedbackVertexSetFeasible i ∧
      P (bitEncode (i.1, i.2.1)) = true) : L ∈ NP := by
  classical
  let graph := fun i : FeedbackVertexSetInstance => (i.1, i.2.1)
  have hi := isPolyTime_id (α := FeedbackVertexSetInstance)
  have hg : IsPolyTime graph := polyProd (polyFst hi) (polyFst (polySnd hi))
  let f := fun x : List Bool => (bitDecode x).elim [] (bitEncode ∘ graph)
  have hf : IsPolyTime f := polyDecodeThen (hg.comp polyEncode) []
  have he : L = fun x => boundedForest x && (P ∘ f) x := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [spec]
    cases hx : bitDecode (α := FeedbackVertexSetInstance) x with
    | none => simp [boundedForest, hx]
    | some i => simp [boundedForest, budget, hx, f, graph, and_assoc]
  rw [he]
  exact and_mem_NP boundedForest_mem_NP (comp_mem_NP hp hf)

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
