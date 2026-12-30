/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Scans
import CSLibExt.Complexity.NPComplete.TotalColoringMemNP
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.Consequences

/-!
# Checking the restriction to nonempty regular bipartite graphs

Use the total-coloring verifier and the ordinary graph-coloring verifier for two colors.
Positive regular degree bounds the vertex count by twice the length of the edge list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite

open TotalColoring MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polySize polyLengthLe polyEncode)

-- Enforce each verifier's bound separately, not just the combined witness bound.
private theorem both {L M : DecisionProblem} (hl : L ∈ NP) (hm : M ∈ NP) :
    (fun x => L x && M x) ∈ NP := by
  obtain ⟨p, U, hu, hU⟩ := hl
  obtain ⟨q, V, hv, hV⟩ := hm
  let R (z : List Bool × List Bool) :=
    decide (z.2.length ≤ p.eval z.1.length) && U z
  let S (z : List Bool × List Bool) :=
    decide (z.2.length ≤ q.eval z.1.length) && V z
  have hr : IsPolyTime R := by
    simpa [R, Function.comp_def] using
      polyCombinePair ((polySize p).map_fst.comp polyLengthLe) hu
  have hs : IsPolyTime S := by
    simpa [S, Function.comp_def] using
      polyCombinePair ((polySize q).map_fst.comp polyLengthLe) hv
  have proj (f : List Bool → List Bool) (hf : IsPolyTime f) :
      IsPolyTime (fun z : List Bool × List Bool => (z.1, f z.2)) :=
    (PolyRaw.fst.pair (PolyRaw.snd.comp (PolyRaw.of_bits hf))).isPolyTime
  refine ⟨2 * p + 1 + q, _, polyCombinePair ((proj _ polyFirstFrame).comp hr)
    ((proj _ polyAfterFrame).comp hs), fun x => ?_⟩
  rw [Bool.and_eq_true, hU, hV]
  constructor
  · rintro ⟨⟨a, ha, hua⟩, ⟨b, hb, hvb⟩⟩
    refine ⟨delimit a ++ b, ?_, ?_⟩
    · simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      omega
    · simp [R, S, ha, hb, hua, hvb]
  · rintro ⟨w, _, h⟩
    simp only [Function.comp_apply, R, S, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩

private abbrev Inst := TotalColoringInstance

private def clock (i : Inst) := List.range (i.2.1 ++ i.2.1).length

private def near (i : Inst) (v w : ℕ) : Prop :=
  w < i.1 ∧ ¬v = w ∧ ((v, w) ∈ i.2.1 ∨ (w, v) ∈ i.2.1)

private noncomputable def neighbors (i : Inst) (v : ℕ) :=
  (clock i).filter (fun w => flag (near i v w))

open Classical in
private theorem neighbor_count (i : Inst) (h : i.1 ≤ (i.2.1 ++ i.2.1).length) (v : Fin i.1) :
    (neighbors i v).length = (Graph i).degree v := by
  classical
  have he : (neighbors i v).toFinset = ((Graph i).neighborFinset v).image Fin.val := by
    ext w
    simp only [neighbors, List.mem_toFinset, List.mem_filter, clock, List.mem_range, flag_true,
      near, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, hw, hne, hadj⟩
      exact ⟨⟨w, hw⟩, ⟨ne_of_apply_ne Fin.val hne, hadj⟩, rfl⟩
    · rintro ⟨w, ⟨hne, hadj⟩, rfl⟩
      exact ⟨w.isLt.trans_le h, w.isLt, Fin.val_injective.ne hne, hadj⟩
  have hn : (neighbors i v).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hn, he, Finset.card_image_of_injective _ Fin.val_injective,
    SimpleGraph.card_neighborFinset_eq_degree]

open Classical in
private theorem check_degree (k : ℕ) (hk : 0 < k) :
    ∃ f : Inst → Bool, PolyRaw f ∧ ∀ i,
      (f i = true ↔ i.2.2 = k + 1 ∧ 0 < i.1 ∧ (Graph i).IsRegularOfDegree k) := by
  classical
  let ok (i : Inst) := i.2.2 = k + 1 ∧ 0 < i.1 ∧ ¬(i.2.1 ++ i.2.1).length < i.1 ∧
    ∀ v ∈ clock i, ¬(v < i.1 ∧ ¬(neighbors i v).length = k)
  have edges : PolyRaw (fun i : Inst => i.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hc : PolyRaw clock := (edges.append edges).comp PolyRaw.rangeLength
  have hv : PolyRaw (fun z : Inst × ℕ => neighbors z.1 z.2) := by
    apply Scan.filter (r := fun z w => near z.1 z.2 w) (PolyRaw.fst.comp hc)
    have x : PolyRaw (fun z : (Inst × ℕ) × ℕ => z.1.1) := PolyRaw.fst.comp PolyRaw.fst
    have v : PolyRaw (fun z : (Inst × ℕ) × ℕ => z.1.2) := PolyRaw.fst.comp PolyRaw.snd
    have w : PolyRaw (fun z : (Inst × ℕ) × ℕ => z.2) := PolyRaw.snd
    exact (Scan.lt w (x.comp PolyRaw.fst)).and ((Scan.eq v w).neg.and
      ((Scan.contains (v.pair w) (x.comp edges)).or (Scan.contains (w.pair v) (x.comp edges))))
  have hs : Scan ok := by
    unfold ok
    refine (Scan.eq (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.const (k + 1))).and
      ((Scan.lt (PolyRaw.const 0) PolyRaw.fst).and
        ((Scan.lt ((edges.append edges).comp PolyRaw.length) PolyRaw.fst).neg.and ?_))
    apply Scan.all hc
    exact ((Scan.lt PolyRaw.snd (PolyRaw.fst.comp PolyRaw.fst)).and
      (Scan.eq (hv.comp PolyRaw.length) (PolyRaw.const k)).neg).neg
  refine ⟨_, hs, fun i => ?_⟩
  rw [flag_true]
  simp only [ok, not_lt, not_and, not_not]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hb, ht⟩ v
    rw [← neighbor_count i hb]
    exact ht v (List.mem_range.mpr (v.isLt.trans_le hb)) v.isLt
  intro hreg
  have hb : i.1 ≤ (i.2.1 ++ i.2.1).length := by
    let ends := i.2.1.map Prod.fst ++ i.2.1.map Prod.snd
    have sub : Finset.range i.1 ⊆ ends.toFinset := by
      intro v hv
      let x : Fin i.1 := ⟨v, Finset.mem_range.mp hv⟩
      obtain ⟨w, hw⟩ := ((Graph i).degree_pos_iff_exists_adj x).mp (by rw [hreg x]; exact hk)
      rcases (SimpleGraph.fromRel_adj _ _ _).mp hw with ⟨_, he | he⟩
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem he))
      · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem he))
    simpa [ends] using (Finset.card_le_card sub).trans ends.toFinset_card_le
  exact ⟨hb, fun v _ hv => (neighbor_count i hb ⟨v, hv⟩).trans (hreg _)⟩

/-- For positive fixed `k`, total coloring of nonempty `k`-regular bipartite graphs with
`k + 1` colors is in NP, including the checks on the input graph. -/
public theorem regularBipartite_mem_NP (k : ℕ) (hk : 0 < k) :
    totalColoringRegularBipartiteDec k ∈ NP := by
  classical
  obtain ⟨f, hf, he⟩ := check_degree k hk
  have two : PolyRaw (fun i : Inst => (i.1, i.2.1, (2 : ℕ))) :=
    PolyRaw.fst.pair ((PolyRaw.snd.comp PolyRaw.fst).pair (PolyRaw.const 2))
  have h := both totalColoring_mem_NP (both
    (Cslib.Complexity.P_subset_NP (decode_graph hf false))
    (comp_mem_NP GraphColoring.Verification.graphColoringDec_mem_NP
      ((decode_graph two (0, [], 2)).comp polyEncode)))
  refine Eq.mpr (congrArg (fun L => L ∈ NP) ?_) h
  funext x
  apply Bool.eq_iff_iff.mpr
  cases hx : bitDecode (α := Inst) x with
  | none => simp [totalColoringRegularBipartiteDec, totalColoringDec, hx]
  | some i =>
    simp only [totalColoringRegularBipartiteDec, totalColoringDec, hx, decide_eq_true_eq,
      Function.comp_apply, Option.elim_some, GraphColoring.graphColoringDec, bitDecode_bitEncode,
      Bool.and_eq_true, he]
    simp only [WellFormed, TotalColoring.WellFormed, GraphColoring.WellFormed,
      GraphColoring.GraphColoringFeasible, GraphColoring.Graph, Graph, SimpleGraph.IsBipartite]
    tauto

end MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite
