/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetDuallyChordalDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DuallyChordalRaw
import CSLibExt.Complexity.NPComplete.MinimumKConnectedSubgraphSatDecPolyManyOneRedMinimumKConnectedSubgraph
import CSLibExt.Computability.Complexity.Karp.UnaryGraph
import CSLibExt.Computability.Complexity.PairEncodingConverter
import Mathlib.Data.Fin.Embedding

/-!
# SAT reduces to INDEPENDENT SET on dually chordal graphs

Start from Karp's INDEPENDENT SET. Adjoin a universal vertex last, so it is a maximum
neighbour throughout the ordering. In the complement this just adds an isolated vertex:
when the old graph is nonempty, `SimpleGraph.cliqueFree_map_iff` handles even target size one.
Check the bound against the *old* vertex count and send target zero to a fixed yes-instance.

The graph reader follows `CSLibExt.Complexity.NPComplete.MaximumEdgeBicliqueHardness`:
`Karp.UnaryGraph` reads the unary counts and supplies the old edges. In particular, generating
one spoke per vertex does not require a loop bounded by an arbitrary binary integer.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetDuallyChordal

open BitstringEncoding ComplexityTheory
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)
open MinimumKConnectedSubgraph (spokes)
open Cslib.Complexity.Karp Cslib.Complexity.Karp.UnaryGraph
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

variable {n k : ℕ} {bits : List Bool}

-- Certify the identity ordering: the row at position `i` names `n` as its maximum neighbour.
private theorem duallyChordal_of_last {es : List (ℕ × ℕ)}
    (hs : es.Nodup ∧ ∀ e ∈ es, e.1 < n + 1 ∧ e.2 < n + 1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es)
    (h : (edgeGraph (n + 1) es).IsUniversal (Fin.last n)) :
    DuallyChordal (edgeGraph (n + 1) es) := by
  let rows := (List.range (n + 1)).map fun i => (i, i, n, n)
  have mem (i : ℕ) (hi : i < n + 1) : (i, i, n, n) ∈ rows :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have link (i : ℕ) (hi : i < n + 1) (hne : i ≠ n) : (n, i) ∈ es ∨ (i, n) ∈ es :=
    (h (w := ⟨i, hi⟩) (fun he => hne (congrArg Fin.val he.symm))).2
  apply DuallyChordalRaw.duallyChordal_of_orderingOK (rs := rows) hs
  rw [DuallyChordalRaw.orderingOK_iff]
  simp only [rows, List.forall_mem_map, List.mem_range, DuallyChordalRaw.joined_iff]
  refine ⟨List.pairwise_map.mpr (List.pairwise_map.mpr List.pairwise_lt_range),
    fun _ hi => ⟨hi, hi⟩, fun _ _ _ _ he => he, ?_, ?_, ?_⟩
  · intro e he
    exact ⟨⟨_, mem e.1 (hs.2 e he).1, rfl⟩, ⟨_, mem e.2 (hs.2 e he).2.1, rfl⟩⟩
  · intro i hi
    exact ⟨Nat.le_of_lt_succ hi, ⟨_, mem n (Nat.lt_succ_self n), rfl, rfl⟩,
      or_iff_not_imp_left.mpr fun hne => (link i hi (Ne.symm hne)).symm⟩
  · intro _ _ _ _ _ _ i hi _ _
    exact or_iff_not_imp_left.mpr (link i hi)

private theorem last_universal (n : ℕ) (es : List (ℕ × ℕ)) :
    (edgeGraph (n + 1) (spokes n ++ es)).IsUniversal (Fin.last n) := by
  intro v hv
  obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq.mpr hv.symm
  exact ⟨hv, Or.inr (List.mem_append_left _ (List.mem_map.mpr
    ⟨u.val, List.mem_range.mpr u.isLt, rfl⟩))⟩

private theorem cone_wellFormed (hk : 0 < k) (hkn : k ≤ n + 1) (b : List Bool) :
    WellFormed (n + 1, spokes n ++ edgesOfBits n b, k) := by
  have inc (e : ℕ × ℕ) (he : e ∈ spokes n ++ edgesOfBits n b) :
      e.1 < e.2 ∧ e.2 < n + 1 := by
    rcases List.mem_append.mp he with hs | hb
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
      exact ⟨List.mem_range.mp hv, Nat.lt_succ_self n⟩
    · exact ⟨(edge_increasing hb).1, Nat.lt_succ_of_lt (edge_increasing hb).2⟩
  suffices hs : (spokes n ++ edgesOfBits n b).Nodup ∧ ∀ e ∈ spokes n ++ edgesOfBits n b,
      e.1 < n + 1 ∧ e.2 < n + 1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ spokes n ++ edgesOfBits n b from
    ⟨hs, duallyChordal_of_last hs (last_universal n _), hk, hkn⟩
  refine ⟨List.nodup_append.mpr ⟨?_, (wellFormed_edges n k b).1, ?_⟩, ?_⟩
  · exact List.nodup_range.map fun _ _ h => congrArg Prod.fst h
  · rintro e he _ hb rfl
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
    exact (Nat.lt_irrefl n) (edge_increasing hb).2
  · intro e he
    obtain ⟨hlt, hbound⟩ := inc e he
    exact ⟨hlt.trans hbound, hbound, hlt.ne, fun hr => hlt.not_gt (inc _ hr).1⟩

-- In the complement, the old vertices retain exactly their old adjacencies and the last
-- vertex is isolated. This identifies the entire graph with a pushforward, not just a subgraph.
private theorem cone_compl (hb : bits.length = (pairs n).length) :
    (edgeGraph (n + 1) (spokes n ++ edgesOfBits n bits))ᶜ =
      (toGraph n bits)ᶜ.map Fin.castSuccEmb := by
  have iso := SimpleGraph.isIsolated_compl_iff_isUniversal.mpr
    (last_universal n (edgesOfBits n bits))
  ext i j
  rw [SimpleGraph.map_adj]
  cases i using Fin.lastCases with
  | last => simp [iso j, Fin.castSucc_ne_last]
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      rw [SimpleGraph.adj_comm]
      simp [iso i.castSucc, Fin.castSucc_ne_last]
    | cast j =>
      simp only [Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right_right, exists_eq_right,
        SimpleGraph.compl_adj, ne_eq]
      refine and_congr_right fun hij => not_congr ?_
      simp only [edgeGraph, SimpleGraph.fromRel_adj, toGraph, Fin.val_castSucc, ne_eq,
        Fin.castSucc_inj, List.mem_append, spokes, List.mem_map, Prod.mk.injEq,
        i.isLt.ne', j.isLt.ne', and_false, exists_false, false_or]
      refine and_congr_right fun _ => ?_
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · have rev : (j.val, i.val) ∉ edgesOfBits n bits := fun he => h.not_gt (edge_increasing he).1
        rw [or_iff_left rev, mem_edges hb h j.isLt]
      · have rev : (i.val, j.val) ∉ edgesOfBits n bits := fun he => h.not_gt (edge_increasing he).1
        rw [or_iff_right rev, mem_edges hb h i.isLt, adjBits_comm]

private theorem feasible_iff (i : TriangleFreeIndependentSetInstance) :
    TriangleFreeIndependentSetFeasible i ↔ ¬(Graph i)ᶜ.CliqueFree i.2.2 := by
  constructor
  · rintro ⟨s, hs, hi⟩ hf
    exact hf.mono hs s ((SimpleGraph.isNClique_compl _).mpr ⟨hi, rfl⟩)
  · simp only [SimpleGraph.CliqueFree, not_forall, not_not, SimpleGraph.isNClique_compl]
    exact fun ⟨s, h⟩ => ⟨s, h.card_eq.ge, h.isIndepSet⟩

private theorem cone_correct (hb : bits.length = (pairs n).length) (hk : 0 < k) (hkn : k ≤ n) :
    independentSetDuallyChordalDec (bitEncode (n + 1, spokes n ++ edgesOfBits n bits, k)) = true ↔
      ∃ s, (toGraph n bits).IsNIndepSet k s := by
  have : Nonempty (Fin n) := ⟨⟨0, hk.trans_le hkn⟩⟩
  simp only [independentSetDuallyChordalDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right (cone_wellFormed hk (hkn.trans (Nat.le_succ n)) bits), feasible_iff, Graph,
    cone_compl hb,
    SimpleGraph.cliqueFree_map_iff, SimpleGraph.cliqueFree_compl, SimpleGraph.IndepSetFree,
    not_forall, not_not]

private def convert (x : List Bool) : List Bool :=
  let k := (firstFrame (header x)).length
  let n := (firstFrame (header (afterFrame (header x)))).length
  if (cliqueToDensest x).isEmpty then []
  else if decide (k ≤ 0) then bitEncode ((1, [], 1) : TriangleFreeIndependentSetInstance)
  else if decide (k ≤ n) then bitEncode (n + 1, spokes n ++ sourceEdges x, k)
  else []

private theorem polyConvert : IsPolyTime convert := by
  have hh : IsPolyTime header := polyScan _ _ _
  have hk := Unary.length (hh.comp polyFirstFrame)
  have hn := Unary.length (((hh.comp polyAfterFrame).comp hh).comp polyFirstFrame)
  have edges {m : List Bool → ℕ} (hm : Unary m) :
      IsPolyTime fun x => bitEncode (spokes (m x) ++ sourceEdges x) := by
    have row := polyRange hm (f := fun x i => delimit (bitEncode (i, m x)))
      ((polyPack (Unary.length polyFirstFrame).binary hm.lift.binary).comp polyDelimit)
    simpa only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_append,
      spokes, List.flatMap_map] using polyAppend row polySourceEdges
  exact polyIte (CliqueReduction.isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
    (polyIte (hk.le (Unary.const 0)) (polyConst _)
      (polyIte (hk.le hn) (polyPack (hn.add (Unary.const 1)).binary
        (polyPack (edges hn) hk.binary)) (polyConst [])))

private theorem convert_correct (x : List Bool) :
    indSetDec x = independentSetDuallyChordalDec (convert x) := by
  have reject : independentSetDuallyChordalDec [] = false := rfl
  cases hx : decodeKG x with
  | none => simp [indSetDec, kgDec_of_decodeKG_eq_none hx, convert, cliqueToDensest, hx, reject]
  | some t =>
    obtain ⟨k, n, b⟩ := t
    obtain rfl := decodeKG_eq_some_iff.mp hx
    rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true]
    by_cases hb : b.length = (pairs n).length
    · have valid : (bitEncode (n, edgesOfBits n b, k, k.choose 2)).isEmpty = false := by
        change (delimit (bitEncode n) ++ bitEncode (edgesOfBits n b, k, k.choose 2)).isEmpty = false
        cases bitEncode n <;> rfl
      simp only [convert, cliqueToDensest, sourceEdges, decodeKG_encodeKG, hb, ↓reduceIte,
        true_and, valid, Bool.false_eq_true, decide_eq_true_eq]
      simp only [encodeKG, header_unary, firstFrame_delimit, afterFrame_delimit,
        List.length_replicate, Nat.le_zero]
      split_ifs with hz hkn
      · subst k
        refine iff_of_true ⟨∅, by simp [← SimpleGraph.isNClique_compl]⟩ ?_
        simp only [independentSetDuallyChordalDec, bitDecode_bitEncode, decide_eq_true_eq]
        refine ⟨cone_wellFormed (n := 0) (k := 1) (by decide) (by decide) [], {0}, by simp, ?_⟩
        simp [SimpleGraph.isIndepSet_iff]
      · exact (cone_correct hb (Nat.pos_of_ne_zero hz) hkn).symm
      · rw [reject, Bool.false_eq_true, iff_false]
        rintro ⟨s, hs⟩
        exact hkn (hs.card_eq ▸ (by simpa using Finset.card_le_univ s : s.card ≤ n))
    · simp [convert, cliqueToDensest, hb, reject]

/-- **SAT reduces to INDEPENDENT SET on dually chordal graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Brandstädt, Chepoi and Dragan (1998), §9, p. 73 (the four
problems of §1, p. 44, via the universal-vertex construction, p. 45); ISGCI (gc_185). -/
public theorem satDec_polyManyOneRed_independentSetDuallyChordal :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec independentSetDuallyChordalDec :=
  (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    ⟨convert, polyConvert, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetDuallyChordal
