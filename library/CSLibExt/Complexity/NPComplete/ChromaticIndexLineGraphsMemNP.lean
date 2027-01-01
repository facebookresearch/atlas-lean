/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeColoring
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.LineGraph
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.Preimage
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# CHROMATIC INDEX on line graphs belongs to NP

Check EDGE COLORING on the original input. To check that the graph is a line graph and that
`K` is positive, ask for INTERVAL GRAPH COMPLETION on line graphs with budget `(n² + 1) K`.
For positive `K` the complete graph always fits this budget and is an interval graph. Only
the binary budget changes: the query need not enumerate even the isolated vertices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexLineGraphs

open EdgeColoring (EdgeColoringInstance EdgeColoringFeasible)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : EdgeColoringInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2.1

/-- Well-formedness of an instance: well formed for EDGE COLORING (a simple edge list on
`Fin n`), `K > 0`, and the graph is a line graph. -/
def WellFormed (i : EdgeColoringInstance) : Prop :=
  EdgeColoring.WellFormed i ∧ 0 < i.2.2 ∧ MetaMathlibExt.SimpleGraph.IsLineGraph (Graph i)

open Classical in
/-- CHROMATIC INDEX on line graphs as a decision problem over bitstrings. -/
noncomputable def chromaticIndexLineGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := EdgeColoringInstance) x with
  | some i => decide (WellFormed i ∧ EdgeColoringFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open IntervalGraphCompletionLineGraphs (intervalGraphCompletionLineGraphsDec
  intervalGraphCompletionLineGraphs_mem_NP)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)

private def completionQuery (x : List Bool) : List Bool :=
  let n := decodeNat (firstFrame x)
  let k := decodeNat (afterFrame (afterFrame x))
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ encodeNat ((n * n + 1) * k))

private theorem polyCompletionQuery : IsPolyTime completionQuery := by
  have sq := polyEncodeMul polyFirstFrame polyFirstFrame
  have budget := polyEncodeMul (polyEncodeAdd sq (polyConst (encodeNat 1)))
    (polyAfterFrame.comp polyAfterFrame)
  unfold completionQuery
  simpa only [Function.comp_apply, decode_encodeNat] using
    polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) budget)

private theorem decode_completionQuery {x : List Bool} {n k : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es, k)) :
    bitDecode (completionQuery x) = some (n, es, (n * n + 1) * k) := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hb := bitDecode_bitEncode ((n * n + 1) * k)
  rw [BinaryNatEncoding.bitEncode_nat] at hb
  simp only [completionQuery, (Option.some.inj hn : decodeNat (firstFrame x) = n),
    (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = k),
    Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_some, hn, he, hb, Option.map_some]

private theorem complete_feasible (n : ℕ) (es : List (ℕ × ℕ)) {k : ℕ} (hk : 0 < k) :
    IntervalGraphCompletion.IntervalGraphCompletionFeasible (n, es, (n * n + 1) * k) := by
  classical
  let H : SimpleGraph (Fin n) := ⊤
  refine ⟨H, le_top, ?_, fun _ => 0, fun _ => 0, fun _ => le_rfl, ?_⟩
  · have hc := H.card_edgeFinset_le_card_choose_two
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_fin] at hc
    have hle : H.edgeSet.ncard ≤ n * n := by
      rw [← sq]
      exact hc.trans (Nat.choose_le_pow _ _)
    exact (Set.ncard_le_ncard Set.sdiff_subset).trans
      ((hle.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ hk))
  · intro u v huv
    exact iff_of_true ((SimpleGraph.top_adj _ _).mpr huv)
      ⟨0, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

private theorem decision_iff (x : List Bool) :
    chromaticIndexLineGraphsDec x = true ↔ EdgeColoring.edgeColoringDec x = true ∧
      intervalGraphCompletionLineGraphsDec (completionQuery x) = true := by
  classical
  cases hx : bitDecode (α := EdgeColoringInstance) x with
  | none => simp [chromaticIndexLineGraphsDec, EdgeColoring.edgeColoringDec, hx]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    simp only [chromaticIndexLineGraphsDec, EdgeColoring.edgeColoringDec,
      intervalGraphCompletionLineGraphsDec, hx, decode_completionQuery hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hw, hk, hl⟩, hc⟩
      exact ⟨⟨hw, hc⟩, ⟨⟨hw, Nat.mul_pos (Nat.succ_pos _) hk⟩, hl⟩, complete_feasible n es hk⟩
    · rintro ⟨⟨hw, hc⟩, ⟨⟨-, hk⟩, hl⟩, -⟩
      exact ⟨⟨hw, Nat.pos_of_mul_pos_left hk, hl⟩, hc⟩

-- The overall length bound does not enforce the separate bounds of the two verifiers.
private def verify (p q : Polynomial ℕ) (U V : List Bool × List Bool → Bool)
    (z : List Bool × List Bool) : Bool :=
  let a := firstFrame z.2
  let b := afterFrame z.2
  (decide (a.length ≤ p.eval z.1.length) && U (z.1, a)) &&
    (decide (b.length ≤ q.eval z.1.length) && V (z.1, b))

private theorem and_mem_NP {L M : DecisionProblem} (hL : L ∈ NP) (hM : M ∈ NP) :
    (fun x => L x && M x) ∈ NP := by
  obtain ⟨p, U, hu, hU⟩ := hL
  obtain ⟨q, V, hv, hV⟩ := hM
  refine ⟨2 * p + 1 + q, verify p q U V, ?_, fun x => ?_⟩
  · have a := (isPolyTime_swap.comp polyFirstFrame.map_fst).comp isPolyTime_swap
    have b := (isPolyTime_swap.comp polyAfterFrame.map_fst).comp isPolyTime_swap
    have u := polyCombinePair ((polySize p).map_fst.comp polyLengthLe) hu
    have v := polyCombinePair ((polySize q).map_fst.comp polyLengthLe) hv
    unfold verify
    simpa only [Function.comp_apply, Prod.swap, List.length_replicate] using
      polyCombinePair (a.comp u) (b.comp v)
  · rw [Bool.and_eq_true, hU, hV]
    constructor
    · rintro ⟨⟨a, ha, hua⟩, ⟨b, hb, hvb⟩⟩
      refine ⟨delimit a ++ b, ?_, by simp [verify, ha, hua, hb, hvb]⟩
      simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      omega
    · rintro ⟨w, -, hw⟩
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact ⟨⟨firstFrame w, hw.1⟩, ⟨afterFrame w, hw.2⟩⟩

/-- **CHROMATIC INDEX on line graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem chromaticIndexLineGraphs_mem_NP :
    chromaticIndexLineGraphsDec ∈ Cslib.Complexity.NP := by
  have heq : chromaticIndexLineGraphsDec = fun x => EdgeColoring.edgeColoringDec x &&
      (intervalGraphCompletionLineGraphsDec ∘ completionQuery) x := by
    funext x
    rw [Bool.eq_iff_iff, Bool.and_eq_true]
    exact decision_iff x
  rw [heq]
  exact and_mem_NP EdgeColoring.edgeColoring_mem_NP
    (comp_mem_NP intervalGraphCompletionLineGraphs_mem_NP polyCompletionQuery)

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexLineGraphs
