/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TwoDimensionalBandwidthDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BinaryTreePartialGridRecognitionHardness
import CSLibExt.Complexity.NPComplete.TreeMinorContainmentMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Set.Card
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to 2-DIMENSIONAL BANDWIDTH

The reduction preserves the decision on arbitrary bit strings and uses only bound `1`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth

open Bandwidth (BandwidthInstance)
open UnitLengthTreeGridEmbedding (UnitLengthTreeGridEmbeddingInstance Graph
  UnitLengthTreeGridEmbeddingFeasible)
open BinaryTreePartialGridRecognition (binaryTreePartialGridRecognitionDec
  satDec_polyManyOneRed_binaryTreePartialGridRecognition)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private def gridAdjTest (es : List (ℕ × ℕ)) (v u : ℕ) : Bool :=
  !decide (v = u) && (decide ((v, u) ∈ es) || decide ((u, v) ∈ es))

private theorem gridAdjTest_iff {n : ℕ} (es : List (ℕ × ℕ)) (v u : Fin n) :
    gridAdjTest es v u = true ↔ (edgeGraph n es).Adj v u := by
  simp [gridAdjTest, edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]

-- Each layer is a sublist of the supplied vertices, even on arbitrary fold inputs.
private def gridLayer (p : List ℕ × List ℕ × List (ℕ × ℕ)) : List ℕ :=
  p.2.1.filter fun v => decide (v ∈ p.1) ||
    p.2.1.any fun u => gridAdjTest p.2.2 v u && decide (u ∈ p.1)

private def gridFlood (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) : List ℕ :=
  (List.replicate k (List.range n, es)).foldl (fun s g => gridLayer (s, g)) [0]

private theorem gridFlood_iff {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ)) (k : ℕ) (v : Fin n) :
    v.val ∈ gridFlood n es k ↔ ∃ w : (edgeGraph n es).Walk v ⟨0, hn⟩, w.length ≤ k := by
  induction k generalizing v with
  | zero =>
    simp [gridFlood, Fin.ext_iff]
  | succ k ih =>
    have step : gridFlood n es (k + 1) = gridLayer (gridFlood n es k, List.range n, es) := by
      rw [gridFlood, List.replicate_succ', List.foldl_append]
      rfl
    rw [step]
    simp only [gridLayer, List.mem_filter, List.mem_range, v.isLt, true_and, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro (hv | ⟨u, hu, hadj, hmem⟩)
      · obtain ⟨w, hw⟩ := (ih v).mp hv
        exact ⟨w, hw.trans (Nat.le_succ _)⟩
      · obtain ⟨w, hw⟩ := (ih ⟨u, hu⟩).mp hmem
        exact ⟨.cons ((gridAdjTest_iff es v ⟨u, hu⟩).mp hadj) w, by simpa using hw⟩
    · rintro ⟨w, hw⟩
      cases w with
      | nil => exact Or.inl ((ih _).mpr ⟨.nil, Nat.zero_le _⟩)
      | @cons _ u _ h w =>
        exact Or.inr ⟨u, u.isLt, (gridAdjTest_iff es v u).mpr h,
          (ih u).mpr ⟨w, by simpa using hw⟩⟩

private theorem gridDegree_eq {n : ℕ} (es : List (ℕ × ℕ)) (v : Fin n) :
    ((List.range n).filter (gridAdjTest es v)).length = ((edgeGraph n es).neighborSet v).ncard := by
  let ns := (List.range n).filter (gridAdjTest es v)
  have him : (ns.toFinset : Set ℕ) = Fin.val '' (edgeGraph n es).neighborSet v := by
    ext u
    simp only [ns, Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range,
      Set.mem_image, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨hu, h⟩
      exact ⟨⟨u, hu⟩, (gridAdjTest_iff es v ⟨u, hu⟩).mp h, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isLt, (gridAdjTest_iff es v w).mpr hw⟩
  have hd : ns.Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hd, ← Set.ncard_coe_finset, him,
    Set.ncard_image_of_injective _ Fin.val_injective]

private def gridGuard (n : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  (List.range n).all fun v => decide (v ∈ gridFlood n es n) &&
    decide (((List.range n).filter (gridAdjTest es v)).length < 4)

private theorem gridGuard_iff {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ)) :
    gridGuard n es = true ↔ (edgeGraph n es).Connected ∧
      ∀ v, ((edgeGraph n es).neighborSet v).ncard ≤ 3 := by
  simp only [gridGuard, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨(edgeGraph n es).connected_iff_exists_forall_reachable.mpr ⟨⟨0, hn⟩, fun v => ?_⟩,
      fun v => ?_⟩
    · obtain ⟨w, _⟩ := (gridFlood_iff hn es n v).mp (h v v.isLt).1
      exact ⟨w.reverse⟩
    · rw [← gridDegree_eq]
      exact Nat.le_of_lt_succ (h v v.isLt).2
  · rintro ⟨hc, hd⟩ v hv
    let u : Fin n := ⟨v, hv⟩
    obtain ⟨w, hp, _⟩ := hc.exists_path_of_dist u ⟨0, hn⟩
    have hw : w.length < n := by simpa using hp.length_lt
    refine ⟨(gridFlood_iff hn es n u).mpr ⟨w, hw.le⟩, ?_⟩
    exact Nat.lt_succ_of_le ((gridDegree_eq es u).trans_le (hd u))

private theorem unitGrid_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    UnitLengthTreeGridEmbeddingFeasible (n, es) ↔ TwoDimensionalBandwidthFeasible (n, es, 1) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f, f.injective, fun _ _ h => (StatMech.Lattice.hypercubicLattice_adj 2 _ _ |>.mp
      (f.toHom.map_rel' h)).le⟩
  · rintro ⟨f, hi, he⟩
    refine ⟨⟨⟨f, ?_⟩, hi⟩⟩
    intro u v h
    rw [StatMech.Lattice.hypercubicLattice_adj]
    refine le_antisymm (he u v h) (Nat.one_le_iff_ne_zero.mpr ?_)
    intro hz
    apply h.ne (hi (funext fun j => ?_))
    have hj := Finset.single_le_sum (f := fun i => (f u i - f v i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (hj.trans_eq hz)))

-- Only enumerate one more vertex than there are edges, not a binary input bound.
-- A failed check or decode yields an invalid edge list. The target checks simplicity itself.
private def guardedBandwidth (g : UnitLengthTreeGridEmbeddingInstance) : BandwidthInstance :=
  if decide (g.2.length + 1 = g.1) && gridGuard (g.2.length + 1) g.2 then
    (g.1, g.2, 1)
  else (0, [(0, 0)], 1)

private theorem guardedBandwidth_iff (g : UnitLengthTreeGridEmbeddingInstance) :
    (BinaryTreePartialGridRecognition.WellFormed g ∧ UnitLengthTreeGridEmbeddingFeasible g) ↔
      Bandwidth.WellFormed (guardedBandwidth g) ∧
        TwoDimensionalBandwidthFeasible (guardedBandwidth g) := by
  obtain ⟨n, es⟩ := g
  have hw : BinaryTreePartialGridRecognition.WellFormed (n, es) ↔
      Bandwidth.WellFormed (n, es, 1) ∧ (es.length + 1 = n ∧ gridGuard (es.length + 1) es) := by
    simp only [BinaryTreePartialGridRecognition.WellFormed, UnitLengthTreeGridEmbedding.WellFormed,
      Graph, SimpleGraph.isTree_iff_connected_and_card, Nat.card_fin, Bandwidth.WellFormed,
      gridGuard_iff (Nat.succ_pos _)]
    constructor
    · rintro ⟨⟨hs, hc, he⟩, hd⟩
      rw [TreeMinorContainment.card_edgeSet_edgeGraph hs.1 hs.2] at he
      subst n
      exact ⟨hs, rfl, hc, hd⟩
    · rintro ⟨hs, rfl, hc, hd⟩
      exact ⟨⟨hs, hc, by rw [TreeMinorContainment.card_edgeSet_edgeGraph hs.1 hs.2]⟩, hd⟩
  rw [hw, unitGrid_iff]
  simp only [guardedBandwidth, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs with h
  · rw [and_iff_left h]
  · simp [h, Bandwidth.WellFormed]

private theorem gridFlood_bound (s : List ℕ) (l : List (List ℕ × List (ℕ × ℕ))) :
    (bitEncode (l.foldl (fun t g => gridLayer (t, g)) s)).length ≤
      (bitEncode (s, l)).length := by
  induction l generalizing s with
  | nil =>
    simp only [List.foldl_nil, length_bitEncode_prod]
    omega
  | cons g l ih =>
    rw [List.foldl_cons]
    refine (ih (gridLayer (s, g))).trans ?_
    have h : (bitEncode (gridLayer (s, g))).length ≤ (bitEncode g.1).length :=
      length_bitEncode_sublist List.filter_sublist
    simp only [length_bitEncode_prod, length_bitEncode_cons]
    omega

private theorem polyGridGuard : PolyRaw fun es : List (ℕ × ℕ) => gridGuard (es.length + 1) es := by
  have hV : PolyRaw fun es : List (ℕ × ℕ) => List.range (es.length + 1) :=
    (PolyRaw.range_length_comp (PolyRaw.cons (PolyRaw.const (0, 0)) PolyRaw.id)).congr
      fun _ => rfl
  have hstep : PolyRaw gridLayer := by unfold gridLayer gridAdjTest; fun_prop
  have hfold := PolyRaw.foldl hstep Polynomial.X (by simpa using gridFlood_bound)
  have hVEs : PolyRaw fun es : List (ℕ × ℕ) =>
      List.replicate (es.length + 1) (List.range (es.length + 1), es) := by
    refine (PolyRaw.listMap (f := fun es _ => (List.range (es.length + 1), es)) hV
      (PolyRaw.pair (PolyRaw.fst.comp hV) PolyRaw.fst)).congr fun es => ?_
    simp
  have hF : PolyRaw fun es : List (ℕ × ℕ) => gridFlood (es.length + 1) es (es.length + 1) :=
    (PolyRaw.pair (PolyRaw.const [0]) hVEs).comp hfold
  unfold gridGuard
  refine PolyRaw.all_comp hV (PolyRaw.and_comp (PolyRaw.decide_mem PolyRaw.snd
    (PolyRaw.fst.comp hF)) ?_)
  refine PolyRaw.decide_lt (PolyRaw.length_comp (PolyRaw.filter_comp (PolyRaw.fst.comp hV) ?_))
    (PolyRaw.const 4)
  unfold gridAdjTest
  fun_prop

private theorem polyGuardedBandwidth : PolyRaw guardedBandwidth := by
  unfold guardedBandwidth
  exact PolyRaw.ite (PolyRaw.and_comp (by fun_prop) (PolyRaw.snd.comp polyGridGuard))
    (by fun_prop) (PolyRaw.const _)

/-- **SAT reduces to 2-DIMENSIONAL BANDWIDTH.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Miller and Orlin (1985); Bhatt and Cosmadakis (1987). -/
public theorem satDec_polyManyOneRed_twoDimensionalBandwidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoDimensionalBandwidthDec := by
  apply Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_binaryTreePartialGridRecognition
  have h := PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    polyGuardedBandwidth (0, [(0, 0)], 1)
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [Bool.eq_iff_iff]
  cases hx : bitDecode (α := UnitLengthTreeGridEmbeddingInstance) x with
  | none => simp [binaryTreePartialGridRecognitionDec, twoDimensionalBandwidthDec, hx,
      Bandwidth.WellFormed]
  | some g =>
    simpa [binaryTreePartialGridRecognitionDec, twoDimensionalBandwidthDec, hx] using
      guardedBandwidth_iff g

end MetaMathlibExt.Complexity.NPComplete.TwoDimensionalBandwidth
