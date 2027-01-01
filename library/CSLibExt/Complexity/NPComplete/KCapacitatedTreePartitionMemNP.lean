/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KCapacitatedTreePartitionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# k-CAPACITATED TREE PARTITION belongs to NP

The verifier checks that the decoded instance is well formed, that the chosen edges occur in
the input and that their total weight is within budget. When `k > 1`, a row for each vertex `v`
lists at least `k` distinct vertices with natural-number labels. Every listed vertex other than
`v` must have a listed neighbor with a smaller label along a chosen edge. Thus all of them
reach `v`. The verifier need not check acyclicity: a spanning forest preserves reachability
and discarding edges cannot increase the cost.

When `k = 1` no rows are needed. For `k > 1` every vertex of a yes-instance occurs on an edge,
so the rows constructed using shortest-path distances fit in polynomial space even though the
vertex count is in binary.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.KCapacitatedTreePartition

open MetaMathlibExt BitstringEncoding
open BoundedDiameterSpanningTree (BoundedDiameterSpanningTreeInstance endpoints)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Row := ℕ × List (ℕ × ℕ)
private abbrev Certificate := List Edge × List Row

/-! ### Checking the cost and the connected components -/

private def cost (F : List Edge) := (F.map fun e => e.2.2).sum

private def joins (u v : ℕ) (e : Edge) : Bool :=
  decide (e.1 = u) && decide (e.2.1 = v) || decide (e.1 = v) && decide (e.2.1 = u)

private def entryOk (F : List Edge) (r : Row) (p : ℕ × ℕ) : Bool :=
  decide (p.1 = r.1) || r.2.any fun q => decide (q.2 < p.2) && F.any (joins p.1 q.1)

private def rowOk (n k : ℕ) (F : List Edge) (r : Row) : Bool :=
  decide (r.2.map Prod.fst).Nodup && decide (k ≤ r.2.length) &&
    r.2.all fun p => decide (p.1 < n) && entryOk F r p

-- Enumerate row positions, not `n`: the binary vertex count can be exponentially large.
private def rowsOk (n k : ℕ) (F : List Edge) (R : List Row) : Bool :=
  decide (k = 1) || decide (n = 0) ||
    (decide (R.length = n) && decide (R.map Prod.fst = List.range R.length) &&
      R.all (rowOk n k F))

private def check (i : BoundedDiameterSpanningTreeInstance) (c : Certificate) : Bool :=
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  decide (WellFormed i) && c.1.all (fun e => decide (e ∈ i.2.1)) &&
    decide (cost c.1 ≤ i.2.2.2) && rowsOk i.1 i.2.2.1 c.1 c.2

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun z : BoundedDiameterSpanningTreeInstance × Certificate =>
    check z.1 z.2) := by
  unfold check WellFormed endpoints cost rowsOk rowOk entryOk joins
  simp only [Bool.decide_and, List.decide_forall_mem, ← List.dedup_eq_self, ne_eq, decide_not]
  fun_prop

private theorem adj_iff {i : BoundedDiameterSpanningTreeInstance} {F : List Edge} {u v : Fin i.1} :
    (forest i F).Adj u v ↔ u ≠ v ∧ F.any (joins u v) = true := by
  simp only [forest, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_map,
    Prod.mk.injEq, List.any_eq_true, joins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  grind

private theorem rows_sound {i : BoundedDiameterSpanningTreeInstance} {F : List Edge} {R : List Row}
    (h : rowsOk i.1 i.2.2.1 F R = true) (v : Fin i.1) :
    i.2.2.1 ≤ Nat.card ((forest i F).connectedComponentMk v).supp := by
  classical
  let G := forest i F
  simp only [rowsOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with (hk | hn) | ⟨⟨hlen, hkeys⟩, hall⟩
  · rw [hk, Nat.card_coe_set_eq]
    exact (Set.ncard_pos (Set.toFinite _)).2
      ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 rfl⟩
  · have := v.isLt
    omega
  have hv : v.val ∈ R.map Prod.fst := by
    rw [hkeys, hlen]
    exact List.mem_range.mpr v.isLt
  obtain ⟨r, hr, heq⟩ := List.mem_map.mp hv
  have hok := hall r hr
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hnd, hk⟩, he⟩ := hok
  have reach : ∀ d, ∀ p ∈ r.2, p.2 = d → ∀ h : p.1 < i.1, G.Reachable ⟨p.1, h⟩ v := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro p hp hd hlt
      have hstep := (he p hp).2
      simp only [entryOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
        Bool.and_eq_true] at hstep
      rcases hstep with h | ⟨q, hq, hlt', hj⟩
      · rw [show (⟨p.1, hlt⟩ : Fin i.1) = v from Fin.ext (h.trans heq)]
      · have hq' := ih q.2 (hd ▸ hlt') q hq rfl (he q hq).1
        by_cases h : (⟨p.1, hlt⟩ : Fin i.1) = ⟨q.1, (he q hq).1⟩
        · rwa [h]
        exact (adj_iff.mpr ⟨h, List.any_eq_true.mpr hj⟩).reachable.trans hq'
  let S := (G.connectedComponentMk v).supp.toFinset
  have hsub : (r.2.map Prod.fst).toFinset ⊆ S.map Fin.valEmbedding := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    refine Finset.mem_map.mpr ⟨⟨p.1, (he p hp).1⟩, Set.mem_toFinset.mpr ?_, rfl⟩
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2
      (SimpleGraph.ConnectedComponent.eq.mpr (reach _ p hp rfl _))
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_map] at hc
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  exact hk.trans hc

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
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hw, hsub⟩, hcost⟩, hrows⟩ := h
  exact ⟨hw, prune hw (fun _ he => hsub _ he) hcost (rows_sound hrows)⟩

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
    ∃ R, rowsOk i.1 i.2.2.1 F R = true ∧ (bitEncode R).length ≤ 128 * (m + 1) ^ 3 := by
  classical
  by_cases ht : i.2.2.1 = 1 ∨ i.1 = 0
  · refine ⟨[], ?_, Nat.zero_le _⟩
    simp only [rowsOk, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl ht
  have hn : i.1 ≤ 2 * m := (vertices_le hs fun v => lt_of_lt_of_le (by omega) (h v)).trans
    (Nat.mul_le_mul_left 2 hm)
  let G := forest i F
  let S (v : Fin i.1) := (G.connectedComponentMk v).supp.toFinset
  let row (v : Fin i.1) : Row := (v.val, (S v).toList.map fun u => (u.val, G.dist u v))
  have mem (v : Fin i.1) (p : ℕ × ℕ) : p ∈ (row v).2 ↔
      ∃ u : Fin i.1, G.Reachable u v ∧ (u.val, G.dist u v) = p := by
    simp only [row, List.mem_map, Finset.mem_toList, S, Set.mem_toFinset,
      SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
  have len (v : Fin i.1) : (row v).2.length = (S v).card := by
    simp [row]
  refine ⟨(List.finRange i.1).map row, ?_, ?_⟩
  · simp only [rowsOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.length_map, List.length_finRange, List.forall_mem_map]
    refine Or.inr ⟨⟨trivial, ?_⟩, fun v _ => ?_⟩
    · rw [List.map_map]
      exact List.map_coe_finRange_eq_range
    have hlen : i.2.2.1 ≤ (row v).2.length := by
      rw [len]
      simpa only [S, G, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card'] using h v
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨?_, hlen⟩, fun p hp => ?_⟩
    · simp only [row, List.map_map]
      exact (S v).nodup_toList.map Fin.val_injective
    obtain ⟨u, hu, rfl⟩ := (mem v p).mp hp
    refine ⟨u.isLt, ?_⟩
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
      refine ⟨?_, (adj_iff.mp hz).2⟩
      change G.dist z v < G.dist u v
      rw [← hw, SimpleGraph.Walk.length_cons]
      exact Nat.lt_succ_of_le (SimpleGraph.dist_le w)
  · have bound (v : Fin i.1) : (bitEncode (row v)).length ≤
        2 * (2 * m) + 1 + 2 * m * (6 * (2 * m) + 3) := by
      have hlen : (row v).2.length ≤ 2 * m := by
        rw [len]
        exact (Finset.card_le_univ _).trans (by rwa [Fintype.card_fin])
      have hlist := length_bitEncode_list_le (l := (row v).2) (m := 3 * (2 * m) + 1) (by
        intro p hp
        obtain ⟨u, hu, rfl⟩ := (mem v p).mp hp
        obtain ⟨w, hp, hw⟩ := hu.exists_path_of_dist
        have hl := hp.length_lt
        rw [hw, Fintype.card_fin] at hl
        simp only [BinaryNatEncoding.bitEncode_pair_nat_length]
        have hu' := (size_le_self u.val).trans u.isLt.le
        have hd := (size_le_self (G.dist u v)).trans hl.le
        omega)
      rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        ((size_le_self v.val).trans (v.isLt.le.trans hn))) _) ?_
      exact hlist.trans (Nat.mul_le_mul hlen (by omega))
    have hl := length_bitEncode_list_le (l := (List.finRange i.1).map row)
      (List.forall_mem_map.mpr fun v _ => bound v)
    rw [List.length_map, List.length_finRange] at hl
    exact hl.trans ((Nat.mul_le_mul_right _ hn).trans (by nlinarith [Nat.zero_le (m ^ 3)]))

private theorem check_complete {i : BoundedDiameterSpanningTreeInstance}
    (hw : WellFormed i) (hf : KCapacitatedTreePartitionFeasible i) :
    ∃ c, check i c = true ∧ (bitEncode c).length ≤ 256 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨F, hs, -, hsize, hcost⟩ := hf
  have hE : (bitEncode i.2.1).length ≤ (bitEncode i).length := by
    rw [length_bitEncode_prod i, length_bitEncode_prod i.2]
    omega
  obtain ⟨R, hr, hrl⟩ := rows_complete hw.2.1 hs hsize ((length_le_length_bitEncode _).trans hE)
  refine ⟨(F, R), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨hw, fun _ he => hs.subset he⟩, hcost⟩, hr⟩
  · rw [length_bitEncode_prod]
    have hF := (length_bitEncode_sublist hs).trans hE
    nlinarith [Nat.zero_le ((bitEncode i).length ^ 3)]

/-- **k-CAPACITATED TREE PARTITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem kCapacitatedTreePartition_mem_NP :
    kCapacitatedTreePartitionDec ∈ Cslib.Complexity.NP := by
  classical
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have dp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod polyCanonical_nat cp)
  have de := polyDecodable_list (polyDecodable_prod polyDecodable_nat dp)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ KCapacitatedTreePartitionFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod ce cp))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod de dp))
    (polyCanonical_prod ce (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list cp))))
    (polyDecodable_prod de (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list dp))))
    ?_ polyCheck (fun _ _ => check_sound) (Polynomial.C 256 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := BoundedDiameterSpanningTreeInstance) x <;>
      simp [kCapacitatedTreePartitionDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.KCapacitatedTreePartition
