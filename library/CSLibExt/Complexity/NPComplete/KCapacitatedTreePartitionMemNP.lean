/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KCapacitatedTreePartitionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Sort

/-!
# k-CAPACITATED TREE PARTITION belongs to NP

The verifier checks the input endpoints with the GRAPH COLORING verifier, allowing as many
colors as vertices. Each chosen edge carries a suffix sum of weights. For each vertex `v`, a
row lists at least `k` distinct vertices with distances: every listed vertex other than `v`
has a listed neighbor of smaller distance along a chosen edge. Thus all of them reach `v`.
The verifier need not check acyclicity: a spanning forest preserves reachability and discarding
edges cannot increase the cost.

When `k = 1` no rows are needed. Otherwise every vertex of a yes-instance occurs on an edge,
so the rows fit in polynomial space even though the vertex count is in binary.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.KCapacitatedTreePartition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open BoundedDiameterSpanningTree (BoundedDiameterSpanningTreeInstance endpoints)
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le gcInst)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Item := ℕ × Edge
private abbrev Row := ℕ × List (ℕ × ℕ)
private abbrev Certificate := List (ℕ × ℕ) × List (ℕ × ℕ) × List Item × List Row

/-! ### Checking the cost and the connected components -/

private def cost (F : List Edge) := (F.map fun e => e.2.2).sum

private def annotate : List Edge → List Item
  | [] => []
  | e :: F => (cost (e :: F), e) :: annotate F

private def sumsOk (C : List Item) : Bool :=
  (C.zip (C.tail ++ [(0, 0, 0, 0)])).all fun p => decide (p.1.2.2.2 + p.2.1 = p.1.1)

private theorem sumsOk_iff (C : List Item) : sumsOk C = true ↔ C = annotate (C.map Prod.snd) := by
  induction C with
  | nil => simp [sumsOk, annotate]
  | cons a C ih =>
    have step : sumsOk (a :: C) = true ↔
        a.2.2.2 + (C.headD (0, 0, 0, 0)).1 = a.1 ∧ sumsOk C = true := by
      cases C <;> simp [sumsOk]
    rw [step, ih, List.map_cons, annotate, List.cons.injEq]
    have head (F : List Edge) : ((annotate F).headD (0, 0, 0, 0)).1 = cost F := by
      cases F <;> rfl
    refine and_congr_left fun h => ?_
    rw [congrArg (fun l : List Item => (l.headD (0, 0, 0, 0)).1) h, head]
    simp [cost, Prod.ext_iff, eq_comm]

private theorem map_annotate (F : List Edge) : (annotate F).map Prod.snd = F := by
  induction F <;> simp_all [annotate]

private theorem annotate_le {F : List Edge} {a : Item} (ha : a ∈ annotate F) : a.1 ≤ cost F := by
  induction F with
  | nil => simp [annotate] at ha
  | cons e F ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact le_rfl
    · exact (ih h).trans (by simp [cost])

private def joins (u v : ℕ) (a : Item) : Bool :=
  decide (a.2.1 = u) && decide (a.2.2.1 = v) || decide (a.2.1 = v) && decide (a.2.2.1 = u)

private def entryOk (C : List Item) (r : Row) (p : ℕ × ℕ) : Bool :=
  decide (p.1 = r.1) || r.2.any fun q => decide (q.2 < p.2) && C.any (joins p.1 q.1)

private def rowOk (n k : ℕ) (C : List Item) (r : Row) : Bool :=
  ascending Prod.fst r.2 (n, 0) && (decide (k < r.2.length) || decide (r.2.length = k)) &&
    r.2.all (entryOk C r)

private def rowsOk (n k : ℕ) (C : List Item) (R : List Row) : Bool :=
  decide (k = 1) || decide (n = 0) ||
    (decide (R.length = n) && ascending Prod.fst R (n, []) && R.all (rowOk n k C))

private def check (i : BoundedDiameterSpanningTreeInstance) (c : Certificate) : Bool :=
  decide (endpoints i = c.1) && GraphColoring.Verification.ok i.1 i.1 c.1 c.2.1 &&
    decide (0 < i.2.2.1) && decide (0 < i.2.2.2) &&
    c.2.2.1.all (fun a => !decide (i.2.2.2 < a.1) && i.2.1.any fun e => decide (a.2 = e)) &&
    sumsOk c.2.2.1 && rowsOk i.1 i.2.2.1 c.2.2.1 c.2.2.2

private theorem adj_iff {i : BoundedDiameterSpanningTreeInstance} {C : List Item} {u v : Fin i.1} :
    (forest i (C.map Prod.snd)).Adj u v ↔ u ≠ v ∧ C.any (joins u v) = true := by
  simp only [forest, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.map_map,
    List.mem_map, Function.comp_apply, Prod.mk.injEq, List.any_eq_true, joins, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  grind

private theorem rows_sound {i : BoundedDiameterSpanningTreeInstance} {C : List Item} {R : List Row}
    (h : rowsOk i.1 i.2.2.1 C R = true) (v : Fin i.1) :
    i.2.2.1 ≤ Nat.card ((forest i (C.map Prod.snd)).connectedComponentMk v).supp := by
  classical
  let G := forest i (C.map Prod.snd)
  simp only [rowsOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with (hk | hn) | ⟨⟨hlen, hasc⟩, hall⟩
  · rw [hk, Nat.card_coe_set_eq]
    exact (Set.ncard_pos (Set.toFinite _)).2
      ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 rfl⟩
  · have := v.isLt
    omega
  obtain ⟨-, hp, hb⟩ := ascending_iff.mp hasc
  have hv := mem_of_pairwise hp (fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact hb r hr) (by simp [hlen]) v.isLt
  obtain ⟨r, hr, heq⟩ := List.mem_map.mp hv
  have hok := hall r hr
  simp only [rowOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨ha, hk⟩, he⟩ := hok
  obtain ⟨-, hpair, hbound⟩ := ascending_iff.mp ha
  have reach : ∀ d, ∀ p ∈ r.2, p.2 = d → ∀ h : p.1 < i.1, G.Reachable ⟨p.1, h⟩ v := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro p hp hd hlt
      have hstep := he p hp
      simp only [entryOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        Bool.and_eq_true] at hstep
      rcases hstep with h | ⟨q, hq, hlt', hj⟩
      · rw [show (⟨p.1, hlt⟩ : Fin i.1) = v from Fin.ext (h.trans heq)]
      · have hq' := ih q.2 (hd ▸ hlt') q hq rfl (hbound q hq)
        by_cases h : (⟨p.1, hlt⟩ : Fin i.1) = ⟨q.1, hbound q hq⟩
        · rwa [h]
        exact (adj_iff.mpr ⟨h, List.any_eq_true.mpr hj⟩).reachable.trans hq'
  let S := (G.connectedComponentMk v).supp.toFinset
  have hsub : (r.2.map Prod.fst).toFinset ⊆ S.map Fin.valEmbedding := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    refine Finset.mem_map.mpr ⟨⟨p.1, hbound p hp⟩, Set.mem_toFinset.mpr ?_, rfl⟩
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2
      (SimpleGraph.ConnectedComponent.eq.mpr (reach _ p hp rfl _))
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hpair.imp ne_of_lt), List.length_map, Finset.card_map] at hc
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  exact le_trans (by omega : i.2.2.1 ≤ r.2.length) hc

/-- Prune a selection of input edges to a spanning forest, paying for each at most once. -/
private theorem prune {i : BoundedDiameterSpanningTreeInstance} (hw : WellFormed i)
    {F : List Edge} (hsub : F ⊆ i.2.1) (hcost : cost F ≤ i.2.2.2)
    (hsize : ∀ v, i.2.2.1 ≤ Nat.card ((forest i F).connectedComponentMk v).supp) :
    KCapacitatedTreePartitionFeasible i := by
  classical
  obtain ⟨T, hle, ha, heq⟩ := (forest i F).exists_isAcyclic_reachable_eq_le
  let keep (e : Edge) : Prop := e ∈ F ∧ ∃ u v : Fin i.1, e.1 = u.val ∧ e.2.1 = v.val ∧ T.Adj u v
  let L := i.2.1.filter fun e => decide (keep e)
  have mem (e : Edge) : e ∈ L ↔ keep e := by
    simp only [L, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨hsub h.1, h⟩⟩
  have hT : forest i L = T := by
    ext u v
    simp only [forest, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_map,
      Prod.mk.injEq, mem]
    constructor
    · rintro ⟨-, ⟨e, ⟨-, a, b, ha, hb, hab⟩, hu, hv⟩ | ⟨e, ⟨-, a, b, ha, hb, hab⟩, hv, hu⟩⟩
      · rwa [← (Fin.ext (ha.symm.trans hu) : a = u), ← (Fin.ext (hb.symm.trans hv) : b = v)]
      · rw [← (Fin.ext (ha.symm.trans hv) : a = v), ← (Fin.ext (hb.symm.trans hu) : b = u)]
        exact hab.symm
    · intro huv
      have h := hle huv
      simp only [forest, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_map,
        Prod.mk.injEq] at h
      refine ⟨h.1, ?_⟩
      rcases h.2 with ⟨e, he, hu, hv⟩ | ⟨e, he, hv, hu⟩
      · exact Or.inl ⟨e, ⟨he, u, v, hu, hv, huv⟩, hu, hv⟩
      · exact Or.inr ⟨e, ⟨he, v, u, hv, hu, huv.symm⟩, hv, hu⟩
  refine ⟨L, List.filter_sublist, hT ▸ ha, ?_, ?_⟩
  · intro v
    have hs : ((forest i L).connectedComponentMk v).supp =
        ((forest i F).connectedComponentMk v).supp := by
      ext w
      simp only [hT, SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
        heq]
    rw [hs]
    exact hsize v
  · have hnd : i.2.1.Nodup := List.Nodup.of_map (fun e : Edge => (e.1, e.2.1)) hw.1.1
    have hlf : L ⊆ F := fun e he => ((mem e).mp he).1
    obtain ⟨l, hl, hs⟩ := List.subperm_iff.mp ((hnd.filter _).subperm hlf)
    refine le_trans ((hs.map (fun e : Edge => e.2.2)).sum_le_sum fun _ _ => Nat.zero_le _) ?_
    rw [(hl.map _).sum_eq]
    exact hcost

private theorem check_sound {i : BoundedDiameterSpanningTreeInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ KCapacitatedTreePartitionFeasible i := by
  obtain ⟨es, cs, C, R⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, hg⟩, hk⟩, hK⟩, hall⟩, hsum⟩, hrows⟩ := h
  have hw : WellFormed i := ⟨(GraphColoring.Verification.sound hg).1, hk, hK⟩
  refine ⟨hw, prune hw ?_ ?_ (rows_sound hrows)⟩
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨f, hf, heq⟩ := (hall a ha).2
    rwa [heq]
  · have h := (sumsOk_iff C).mp hsum
    have hl : ∀ a ∈ annotate (C.map Prod.snd), a.1 ≤ i.2.2.2 := by
      rw [← h]
      exact fun a ha => (hall a ha).1
    generalize C.map Prod.snd = F at hl ⊢
    cases F with
    | nil => exact Nat.zero_le _
    | cons e F => exact hl (cost (e :: F), e) (List.mem_cons_self ..)

/-! ### Constructing short certificates -/

/-- When every component has more than one vertex, all vertices occur on the input list. -/
private theorem vertices_le {i : BoundedDiameterSpanningTreeInstance} {F : List Edge}
    (hs : F.Sublist i.2.1) (h : ∀ v, 1 < Nat.card ((forest i F).connectedComponentMk v).supp) :
    i.1 ≤ 2 * i.2.1.length := by
  have hsub : List.range i.1 ⊆ i.2.1.map Prod.fst ++ i.2.1.map (fun e => e.2.1) := by
    intro x hx
    let v : Fin i.1 := ⟨x, List.mem_range.mp hx⟩
    obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp (h v)
    have hnt : ((forest i F).connectedComponentMk v).supp.Nontrivial := ⟨a, ha, b, hb, hab⟩
    obtain ⟨w, hw, hne⟩ := hnt.exists_ne v
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hw
    obtain ⟨p⟩ := hw.symm
    cases p with
    | nil => exact (hne rfl).elim
    | cons he _ =>
      simp only [forest, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_map,
        Prod.mk.injEq] at he
      rw [List.mem_append]
      rcases he.2 with ⟨e, he, hv, -⟩ | ⟨e, he, -, hv⟩
      · exact Or.inl (List.mem_map.mpr ⟨e, hs.subset he, hv⟩)
      · exact Or.inr (List.mem_map.mpr ⟨e, hs.subset he, hv⟩)
  simpa [two_mul] using (List.nodup_range.subperm hsub).length_le

private theorem rows_complete {i : BoundedDiameterSpanningTreeInstance} {F : List Edge}
    (hk : 0 < i.2.2.1) (hs : F.Sublist i.2.1)
    (h : ∀ v, i.2.2.1 ≤ Nat.card ((forest i F).connectedComponentMk v).supp)
    {m : ℕ} (hm : i.2.1.length ≤ m) :
    ∃ R, rowsOk i.1 i.2.2.1 (annotate F) R = true ∧ (bitEncode R).length ≤ 128 * (m + 1) ^ 3 := by
  classical
  by_cases ht : i.2.2.1 = 1 ∨ i.1 = 0
  · refine ⟨[], ?_, Nat.zero_le _⟩
    simp only [rowsOk, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl ht
  have hn : i.1 ≤ 2 * m := (vertices_le hs fun v => lt_of_lt_of_le (by omega) (h v)).trans
    (Nat.mul_le_mul_left 2 hm)
  let G := forest i F
  let S (v : Fin i.1) := (G.connectedComponentMk v).supp.toFinset
  let row (v : Fin i.1) : Row := (v.val, ((S v).sort (· ≤ ·)).map fun u => (u.val, G.dist u v))
  have mem (v : Fin i.1) (p : ℕ × ℕ) : p ∈ (row v).2 ↔
      ∃ u : Fin i.1, G.Reachable u v ∧ (u.val, G.dist u v) = p := by
    simp only [row, List.mem_map, Finset.mem_sort, S, Set.mem_toFinset,
      SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  have len (v : Fin i.1) : (row v).2.length = (S v).card := by
    simp [row]
  refine ⟨(List.finRange i.1).map row, ?_, ?_⟩
  · simp only [rowsOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.length_map, List.length_finRange, List.forall_mem_map]
    refine Or.inr ⟨⟨trivial, ascending_iff.mpr ⟨?_, ?_, ?_⟩⟩, fun v _ => ?_⟩
    · apply List.length_pos_iff.mp
      simp only [List.length_map, List.length_finRange]
      omega
    · rw [List.map_map, List.pairwise_map]
      exact List.pairwise_lt_finRange _
    · simp only [List.forall_mem_map]
      exact fun v _ => v.isLt
    have hlen : i.2.2.1 ≤ (row v).2.length := by
      rw [len]
      simpa only [S, G, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card'] using h v
    simp only [rowOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨ascending_iff.mpr ⟨List.length_pos_iff.mp (hk.trans_le hlen), ?_, ?_⟩,
      by omega⟩, ?_⟩
    · simp only [row, List.map_map, List.pairwise_map]
      exact (Finset.sortedLT_sort _).pairwise
    · intro p hp
      obtain ⟨u, -, rfl⟩ := (mem v p).mp hp
      exact u.isLt
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := (mem v p).mp hp
      rw [entryOk, Bool.or_eq_true, decide_eq_true_eq]
      by_cases huv : u = v
      · exact Or.inl (congrArg Fin.val huv)
      obtain ⟨w, hw⟩ := hu.exists_walk_length_eq_dist
      cases w with
      | nil => exact (huv rfl).elim
      | @cons _ z _ hz w =>
        refine Or.inr (List.any_eq_true.mpr ⟨(z.val, G.dist z v), (mem v _).mpr
          ⟨z, w.reachable, rfl⟩, ?_⟩)
        rw [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · change G.dist z v < G.dist u v
          rw [← hw, SimpleGraph.Walk.length_cons]
          exact Nat.lt_succ_of_le (SimpleGraph.dist_le w)
        · exact (adj_iff (i := i) (C := annotate F) (u := u) (v := z) |>.mp
            (by rw [map_annotate]; exact hz)).2
  · have bound (v : Fin i.1) : (bitEncode (row v)).length ≤
        2 * (2 * m) + 1 + 2 * m * (6 * (2 * m) + 3) := by
      have hsize : v.val.size ≤ 2 * m := Nat.size_le.mpr ((v.isLt.trans_le hn).trans
        Nat.lt_two_pow_self)
      have hlen : (row v).2.length ≤ 2 * m := by
        rw [len]
        exact (Finset.card_le_univ _).trans (by rwa [Fintype.card_fin])
      have hlist := GraphColoring.Verification.witness_length_le (row v).2 (2 * m) (by
        intro p hp
        obtain ⟨u, hu, rfl⟩ := (mem v p).mp hp
        obtain ⟨w, hp, hw⟩ := hu.exists_path_of_dist
        have hl := hp.length_lt
        rw [hw, Fintype.card_fin] at hl
        exact ⟨u.isLt.trans_le hn, hl.trans_le hn⟩)
      change (delimit (bitEncode v.val) ++ bitEncode (row v).2).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      exact Nat.add_le_add (by omega) (hlist.trans (Nat.mul_le_mul_right _ hlen))
    have hl := length_encode_list_le ((List.finRange i.1).map row)
      (List.forall_mem_map.mpr fun v _ => bound v)
    rw [List.length_map, List.length_finRange] at hl
    exact hl.trans ((Nat.mul_le_mul_right _ hn).trans (by nlinarith [Nat.zero_le (m ^ 3)]))

private theorem check_complete {x : List Bool} {i : BoundedDiameterSpanningTreeInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : KCapacitatedTreePartitionFeasible i) :
    ∃ c, check i c = true ∧ (bitEncode c).length ≤ 256 * (x.length + 1) ^ 3 := by
  obtain ⟨F, hs, -, hsize, hcost⟩ := hf
  have hL : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hbits : i.1.size ≤ x.length + 1 ∧ i.2.2.2.size ≤ x.length + 1 := by
    obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hx
    obtain ⟨_, d, rfl, -, hd⟩ := decoded_pair_parts hb
    obtain ⟨_, f, rfl, -, hf⟩ := decoded_pair_parts hd
    have h₁ : i.1.size ≤ a.length + 1 := by
      rw [← (show decodeNat a = i.1 from Option.some.inj ha)]
      exact ResourceConstrainedScheduling.size_decodeNat_le a
    have h₂ : i.2.2.2.size ≤ f.length + 1 := by
      rw [← (show decodeNat f = i.2.2.2 from Option.some.inj hf)]
      exact ResourceConstrainedScheduling.size_decodeNat_le f
    simp only [List.length_append, length_delimit]
    omega
  have hg : GraphColoring.GraphColoringFeasible (i.1, endpoints i, i.1) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph i.1 (endpoints i)).colorable_of_fintype
  obtain ⟨cs, hcs, hcl, hcb⟩ := GraphColoring.Verification.complete hw.1 hg
  obtain ⟨R, hr, hrl⟩ := rows_complete hw.2.1 hs hsize hL
  have hmem (a : Item) (ha : a ∈ annotate F) : a.2 ∈ i.2.1 := by
    apply hs.subset
    simpa only [map_annotate] using (List.mem_map_of_mem (f := Prod.snd) ha)
  refine ⟨(endpoints i, cs, annotate F, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, List.any_eq_true, sumsOk_iff, map_annotate]
    exact ⟨⟨⟨⟨⟨⟨trivial, hcs⟩, hw.2.1⟩, hw.2.2⟩, fun a ha =>
      ⟨(annotate_le ha).trans hcost, a.2, hmem a ha, rfl⟩⟩, trivial⟩, hr⟩
  · have hE : (endpoints i).length ≤ x.length := by simpa [endpoints] using hL
    have he := length_encode_list_le (endpoints i) (B := 3 * (x.length + 1) + 1) (by
      intro e he
      obtain ⟨hu, hv, -⟩ := hw.1.2 e he
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have := Nat.size_le_size hu.le
      have := Nat.size_le_size hv.le
      omega)
    have hc := GraphColoring.Verification.witness_length_le cs (2 * (endpoints i).length) hcb
    have ha := length_encode_list_le (annotate F) (B := 7 * (x.length + 1) + 3) (by
      intro a ha
      obtain ⟨hu, hv, -⟩ := hw.1.2 (a.2.1, a.2.2.1) (List.mem_map_of_mem (hmem a ha))
      have ht := (annotate_le ha).trans hcost
      have hw' : a.2.2.2 ≤ i.2.2.2 := by
        have : a.2.2.2 ∈ F.map (fun e => e.2.2) := List.mem_map_of_mem (by
          simpa only [map_annotate] using (List.mem_map_of_mem (f := Prod.snd) ha))
        exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ this).trans hcost
      have := Nat.size_le_size ht
      have := Nat.size_le_size hw'
      have : a.2.1.size ≤ i.1.size := Nat.size_le_size hu.le
      have : a.2.2.1.size ≤ i.1.size := Nat.size_le_size hv.le
      change (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2.1) ++
        (delimit (bitEncode a.2.2.1) ++ bitEncode a.2.2.2))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      omega)
    have hA : (annotate F).length ≤ x.length := by
      rw [← List.length_map (f := Prod.snd), map_annotate]
      exact hs.length_le.trans hL
    have he' := he.trans (Nat.mul_le_mul_right _ hE)
    have hc' := hc.trans (Nat.mul_le_mul (hcl.le.trans hE)
      (show 6 * (2 * (endpoints i).length) + 3 ≤ 6 * (2 * x.length) + 3 by omega))
    have ha' := ha.trans (Nat.mul_le_mul_right _ hA)
    change (delimit (bitEncode (endpoints i)) ++ (delimit (bitEncode cs) ++
      (delimit (bitEncode (annotate F)) ++ bitEncode R))).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith [Nat.zero_le (x.length ^ 3)]

/-! ### The verifier on bit strings -/

private abbrev Bits := List Bool

private def keyLt (_ a b : Bits) := decide (decodeNat (firstFrame a) < decodeNat (firstFrame b))

/-- Both kinds of sorted list have a natural first field. The sentinel `(n, [])` has the
same encoding as `(n, 0)`. -/
private def ascRaw (N L : Bits) :=
  all2 keyLt [] L (afterFrame L ++ delimit (delimit N))

private def joinsRaw (uv a : Bits) :=
  let x := firstFrame (afterFrame a)
  let y := firstFrame (afterFrame (afterFrame a))
  decide (decodeNat x = decodeNat (firstFrame uv)) &&
    decide (decodeNat y = decodeNat (afterFrame uv)) ||
    decide (decodeNat x = decodeNat (afterFrame uv)) &&
    decide (decodeNat y = decodeNat (firstFrame uv))

private def parentRaw (cp q : Bits) :=
  decide (decodeNat (afterFrame q) < decodeNat (afterFrame (afterFrame cp))) &&
    anyF joinsRaw (delimit (firstFrame (afterFrame cp)) ++ firstFrame q) (firstFrame cp)

private def entryRaw (cr p : Bits) :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame (afterFrame cr))) ||
    anyF parentRaw (delimit (firstFrame cr) ++ p) (afterFrame (afterFrame cr))

private def rowRaw (ctx r : Bits) :=
  let k := firstFrame (afterFrame ctx)
  ascRaw (firstFrame ctx) (afterFrame r) && (frameLt k (afterFrame r) ||
    frameCountEq k (afterFrame r)) && allF entryRaw (delimit (afterFrame (afterFrame ctx)) ++ r)
      (afterFrame r)

private def endpointRaw (_ e p : Bits) :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame p)) &&
    decide (decodeNat (firstFrame (afterFrame e)) = decodeNat (afterFrame p))

private def sameRaw (a e : Bits) :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame e)) &&
    decide (decodeNat (firstFrame (afterFrame a)) = decodeNat (firstFrame (afterFrame e))) &&
    decide (decodeNat (afterFrame (afterFrame a)) = decodeNat (afterFrame (afterFrame e)))

private def itemRaw (ke a : Bits) :=
  !decide (decodeNat (firstFrame ke) < decodeNat (firstFrame a)) &&
    anyF sameRaw (afterFrame a) (afterFrame ke)

private def sumStep (_ a b : Bits) :=
  decide (decodeNat (afterFrame (afterFrame (afterFrame a))) + decodeNat (firstFrame b) =
    decodeNat (firstFrame a))

private def fields (N E k K P B C R : Bits) :=
  all2 endpointRaw [] E P && GraphColoring.Verification.gcCheck (gcInst N P) B &&
    decide (decodeNat [] < decodeNat k) && decide (decodeNat [] < decodeNat K) &&
    allF itemRaw (delimit K ++ E) C &&
    (frameCountEq [] C || all2 sumStep [] C (afterFrame C ++ delimit [false, false, false])) &&
    (decide (decodeNat k = decodeNat [true]) || decide (decodeNat N = decodeNat []) ||
      (frameCountEq N R && ascRaw N R && allF rowRaw (delimit N ++ (delimit k ++ C)) R))

private def raw (x w : Bits) :=
  fields (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
    (afterFrame (afterFrame (afterFrame x))) (firstFrame w) (firstFrame (afterFrame w))
    (firstFrame (afterFrame (afterFrame w))) (afterFrame (afterFrame (afterFrame w)))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := BoundedDiameterSpanningTreeInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2

/-! ### Agreement with the decoded check -/

/-- Compare each frame with its successor, using a specified final frame. -/
private theorem shifted {α : Type} [BitstringEncoding α] {L t : Bits} {l : List α} {a : α}
    (hl : bitDecode L = some l) (ht : bitDecode t = some a) :
    bitDecode (afterFrame L ++ delimit t) = some (l.tail ++ [a]) := by
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp hl
  have hd : L = (ps.map delimit).flatten := blocks_decode_sound hp
  subst L
  have he : afterFrame (ps.map delimit).flatten ++ delimit t =
      ((ps.tail ++ [t]).map delimit).flatten := by cases ps <;> simp
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [he, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂]
  exact List.rel_append (by cases List.mapM_eq_some_iff_forall₂.mp hm with
    | nil => exact List.Forall₂.nil
    | cons _ h => exact h) (List.Forall₂.cons ht List.Forall₂.nil)

private theorem ascRaw_eq {α : Type} [BitstringEncoding α] {z : α} (hz : bitDecode [] = some z)
    {N L : Bits} {l : List (ℕ × α)} (hl : bitDecode L = some l) :
    ascRaw N L = ascending Prod.fst l (decodeNat N, z) := by
  have hs : bitDecode (delimit N) = some (decodeNat N, z) := by
    have hu := undelimit_delimit N []
    rw [List.append_nil] at hu
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, hu, Option.bind_some, hz]
    rfl
  rw [ascRaw, all2_decode hl (shifted hl hs) (Q := fun a b => decide (a.1 < b.1))
    (fun x y a b hx hy => by
      rw [keyLt, Option.some.inj (decode_pair_fields hx).1,
        Option.some.inj (decode_pair_fields hy).1])]
  rfl

private theorem parentRaw_eq {C p q : Bits} {c : List Item} {u v : ℕ × ℕ}
    (hc : bitDecode C = some c) (hu : bitDecode p = some u) (hv : bitDecode q = some v) :
    parentRaw (delimit C ++ p) q = (decide (v.2 < u.2) && c.any (joins u.1 v.1)) := by
  obtain ⟨hu₁, hu₂⟩ := decode_pair_fields hu
  obtain ⟨hv₁, hv₂⟩ := decode_pair_fields hv
  simp only [parentRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hv₂,
    Option.some.inj hu₂]
  rw [anyF_decode hc (Q := joins u.1 v.1) (fun a e ha => ?_)]
  obtain ⟨hx, hy⟩ := decode_pair_fields (decode_pair_fields ha).2
  simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hx,
    Option.some.inj (decode_pair_fields hy).1, Option.some.inj hu₁, Option.some.inj hv₁, joins]

private theorem entryRaw_eq {C r p : Bits} {c : List Item} {a : Row} {u : ℕ × ℕ}
    (hc : bitDecode C = some c) (ha : bitDecode r = some a) (hu : bitDecode p = some u) :
    entryRaw (delimit C ++ r) p = entryOk c a u := by
  obtain ⟨hv, hl⟩ := decode_pair_fields ha
  simp only [entryRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hv,
    Option.some.inj (decode_pair_fields hu).1]
  rw [anyF_decode hl (fun q v hq => parentRaw_eq hc hu hq)]
  rfl

private theorem rowRaw_eq {C r : Bits} {c : List Item} {a : Row}
    (hc : bitDecode C = some c) (ha : bitDecode r = some a) (N k : Bits) :
    rowRaw (delimit N ++ (delimit k ++ C)) r = rowOk (decodeNat N) (decodeNat k) c a := by
  have hl := (decode_pair_fields ha).2
  simp only [rowRaw, firstFrame_delimit, afterFrame_delimit, frameLt_decode hl,
    frameCountEq_decode hl, ascRaw_eq (z := 0) rfl hl]
  rw [allF_decode hl (fun p u hp => entryRaw_eq hc ha hp)]
  rfl

private theorem endpointRaw_eq {E P : Bits} {es : List Edge} {ps : List (ℕ × ℕ)}
    (he : bitDecode E = some es) (hp : bitDecode P = some ps) :
    all2 endpointRaw [] E P = decide (es.map (fun e => (e.1, e.2.1)) = ps) := by
  rw [all2_decode he hp (Q := fun e p => decide ((e.1, e.2.1) = p)) (fun x y e p hx hy => by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hx
    obtain ⟨h₃, h₄⟩ := decode_pair_fields hy
    rw [endpointRaw, Option.some.inj h₁, Option.some.inj h₃, Option.some.inj h₄,
      Option.some.inj (decode_pair_fields h₂).1, Bool.eq_iff_iff]
    simp [Prod.ext_iff])]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_iff_zip]
  simp only [List.all_eq_true, decide_eq_true_eq, Prod.forall]

private theorem itemRaw_eq {E a : Bits} {es : List Edge} {b : Item}
    (he : bitDecode E = some es) (ha : bitDecode a = some b) (K : Bits) :
    itemRaw (delimit K ++ E) a =
      (!decide (decodeNat K < b.1) && es.any fun e => decide (b.2 = e)) := by
  obtain ⟨ht, hb⟩ := decode_pair_fields ha
  obtain ⟨hu, hy⟩ := decode_pair_fields hb
  obtain ⟨hv, hw⟩ := decode_pair_fields hy
  simp only [itemRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj ht]
  rw [anyF_decode he (Q := fun e => decide (b.2 = e)) (fun x e hx => ?_)]
  obtain ⟨hu', hy'⟩ := decode_pair_fields hx
  obtain ⟨hv', hw'⟩ := decode_pair_fields hy'
  simp only [sameRaw, Option.some.inj hu, Option.some.inj hv, Option.some.inj hw,
    Option.some.inj hu', Option.some.inj hv', Option.some.inj hw']
  rw [Bool.eq_iff_iff]
  simp [Prod.ext_iff, and_assoc]

private theorem sumsRaw_eq {C : Bits} {c : List Item} (hc : bitDecode C = some c) :
    (frameCountEq [] C || all2 sumStep [] C (afterFrame C ++ delimit [false, false, false])) =
      sumsOk c := by
  have hz : bitDecode [false, false, false] = some ((0, 0, 0, 0) : Item) := rfl
  rw [frameCountEq_decode hc, all2_decode hc (shifted hc hz)
    (Q := fun a b => decide (a.2.2.2 + b.1 = a.1)) (fun x y a b hx hy => by
      obtain ⟨ha, he⟩ := decode_pair_fields hx
      have hw := (decode_pair_fields (decode_pair_fields he).2).2
      rw [sumStep, Option.some.inj hw, Option.some.inj (decode_pair_fields hy).1,
        Option.some.inj ha])]
  cases c <;> simp [sumsOk, show decodeNat [] = 0 from rfl]

private theorem raw_eq {x w : Bits} {i : BoundedDiameterSpanningTreeInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : raw x w = check i c := by
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨he, hb⟩ := decode_pair_fields hx'
  obtain ⟨hk, hK⟩ := decode_pair_fields hb
  obtain ⟨hp, hw'⟩ := decode_pair_fields hw
  obtain ⟨hB, hcr⟩ := decode_pair_fields hw'
  obtain ⟨hc, hr⟩ := decode_pair_fields hcr
  have hg : GraphColoring.Verification.gcCheck (gcInst (firstFrame x) (firstFrame w))
      (firstFrame (afterFrame w)) = GraphColoring.Verification.ok i.1 i.1 c.1 c.2.1 := by
    simp only [GraphColoring.Verification.gcCheck, gcInst, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      Option.bind_some, hn, hp, hB, Option.map_some]
  rw [raw, fields, endpointRaw_eq he hp, hg, allF_decode hc (fun a b ha => itemRaw_eq he ha _),
    sumsRaw_eq hc, frameCountEq_decode hr, ascRaw_eq (z := ([] : List (ℕ × ℕ))) rfl hr,
    allF_decode hr (fun r a ha => rowRaw_eq hc ha _ _), Option.some.inj hn, Option.some.inj hk,
    Option.some.inj hK]
  rfl

/-! ### Polynomial running time -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyAsc {N L : Bits → Bits} (hn : IsPolyTime N) (hl : IsPolyTime L) :
    IsPolyTime fun s => ascRaw (N s) (L s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have d := StreamScan.polyDelimit
  exact polyAll2 (P := keyLt) (polyNatLt ((a.comp f).comp f) ((a.comp a).comp f)) (polyConst [])
    hl (StreamScan.polyAppend (hl.comp a) ((hn.comp d).comp d))

private theorem polyRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := (a.comp a).comp f
  have y := ((a.comp a).comp a).comp f
  have hj : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.and (polyNatEq x (f.comp f)) (polyNatEq y (f.comp a)))
      (combine Bool.and (polyNatEq x (f.comp a)) (polyNatEq y (f.comp f)))
  have hp : IsPolyTime fun s => parentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (a.comp a) ((f.comp a).comp a))
      (polyAnyF hj (polyPack ((f.comp a).comp f) (a.comp f)) (f.comp f))
  have he : IsPolyTime fun s => entryRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (a.comp f) ((f.comp a).comp f))
      (polyAnyF hp (polyPack (f.comp f) a) ((f.comp a).comp a))
  have k := (f.comp a).comp f
  have l := a.comp a
  exact combine Bool.and (combine Bool.and (polyAsc (f.comp f) l)
    (combine Bool.or (polyFrameLt k l) (polyFrameCountEq k l)))
    (polyAllF he (polyPack ((f.comp a).comp a) a) l)

private theorem polyFields {N E k K P B C R : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hk : IsPolyTime k) (hK : IsPolyTime K) (hp : IsPolyTime P) (hb : IsPolyTime B)
    (hc : IsPolyTime C) (hr : IsPolyTime R) :
    IsPolyTime fun s => fields (N s) (E s) (k s) (K s) (P s) (B s) (C s) (R s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have d := StreamScan.polyDelimit
  have z := polyConst []
  have hep := polyAll2 (P := endpointRaw) (combine Bool.and
    (polyNatEq ((a.comp f).comp f) ((a.comp a).comp f))
    (polyNatEq (((a.comp f).comp a).comp f) ((a.comp a).comp a))) z he hp
  have hg := (StreamScan.polyPair (StreamScan.polyAppend
    (StreamScan.polyAppend (hn.comp d) (hp.comp d)) hn) hb).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hsame : IsPolyTime fun s => sameRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq (f.comp f) (a.comp f))
      (polyNatEq ((f.comp a).comp f) ((a.comp a).comp f)))
      (polyNatEq ((f.comp a).comp a) ((a.comp a).comp a))
  have hitems := polyAllF (P := itemRaw) (combine Bool.and
    (polyNotB (polyNatLt (f.comp f) (a.comp f))) (polyAnyF hsame (a.comp a) (f.comp a)))
    (polyPack hK he) hc
  have hstep := polyAll2 (P := sumStep) (ResourceConstrainedScheduling.polyAddEq
    ((((a.comp f).comp a).comp a).comp a) ((a.comp a).comp f) ((a.comp f).comp f)) z hc
    (StreamScan.polyAppend (hc.comp a) (polyConst (delimit [false, false, false])))
  have hrows := combine Bool.and (combine Bool.and (polyFrameCountEq hn hr) (polyAsc hn hr))
    (polyAllF polyRow (polyPack hn (polyPack hk hc)) hr)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and hep hg) (polyNatLt z hk)) (polyNatLt z hK)) hitems)
    (combine Bool.or (polyFrameCountEq z hc) hstep)) (combine Bool.or (combine Bool.or
      (polyNatEq hk (polyConst [true])) (polyNatEq hn z)) hrows)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := f.comp hu
  have w := a.comp hu
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hedge := polyDecodable_prod polyDecodable_nat hpair
  have hi : PolyDecodable BoundedDiameterSpanningTreeInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hedge) hpair)
  have hc : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list hpair)
    (polyDecodable_prod (polyDecodable_list hpair) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat hedge))
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_list hpair)))))
  have hr : IsPolyTime fun s => raw (firstFrame s |> StreamScan.unframeBits)
      (afterFrame s |> StreamScan.unframeBits) :=
    polyFields (x.comp f) ((x.comp a).comp f) (((x.comp a).comp a).comp f)
      (((x.comp a).comp a).comp a) (w.comp f) ((w.comp a).comp f) (((w.comp a).comp a).comp f)
      (((w.comp a).comp a).comp a)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hi _ x) (hc _ w)) hr) ?_
  rintro ⟨u, v⟩
  have henc : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **k-CAPACITATED TREE PARTITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem kCapacitatedTreePartition_mem_NP :
    kCapacitatedTreePartitionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 256 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := BoundedDiameterSpanningTreeInstance) x with
  | none => simp [kCapacitatedTreePartitionDec, hx, verify]
  | some i =>
    simp only [kCapacitatedTreePartitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := check_complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl, by
        simp [verify, hx, raw_eq hx (bitDecode_bitEncode c), hc]⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        apply check_sound (c := c)
        simpa [verify, hx, hw, raw_eq hx hw] using hv

end MetaMathlibExt.Complexity.NPComplete.KCapacitatedTreePartition
